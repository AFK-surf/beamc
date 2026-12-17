import BeamcProofs.Sim.BeamToSsa.LiftBinaryHeaderSliceSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryHeaderSlice

open Spec FullMachine BeamcCore.Lift

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

private theorem target_some : (LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external).isSome = true := by
  with_unfolding_all rfl

def target : LiftSsaExt.Program := (LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external).get target_some

theorem target_projected : LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external = some target :=
  (Option.some_get target_some).symm

theorem target_entry : target.tables.exports 31 32 2 = .function 0 := by
  with_unfolding_all rfl

def targetStart : LiftSsaExt.Block := .reference (.prim ⟨.bsStartMatch, [.param 5], [7], some 12⟩)
def targetHeader : LiftSsaExt.Block :=
  .reference (.prim ⟨.bsGetInteger 1 .big false, [.param 8, .param 9], [9], some 13⟩)
def targetSkip : LiftSsaExt.Block := .primitive (.bsSkipInteger 1) [.param 8, .param 11] [] (some 14)
def targetPayload : LiftSsaExt.Block :=
  .reference (.prim ⟨.bsGetBinary 8, [.param 8, .param 6], [11], some 15⟩)
def targetTail : LiftSsaExt.Block := .primitive (.bsTestTail 0) [.param 8] [12] none

private def jumpRow (edge : FullSsa.Edge) : LiftSsaExt.Block :=
  .reference (.control (.condBr (.constant (.bool true)) edge edge))

private def constantRow (slot : Nat) (value : Int) : LiftSsaExt.Block :=
  .reference (.prim ⟨.move, [.constant (.int value)], [slot], none⟩)

private def returnRow (slot : Nat) : LiftSsaExt.Block := .reference (.control (.retMany [.param slot]))

private def targetRows : Array LiftSsaExt.Block :=
  #[.reference (.control (.checkReductions 1)), jumpRow ⟨2, [(4, .param 1), (5, .param 2)]⟩,
    targetStart, constantRow 8 8, targetHeader, constantRow 10 3, targetSkip, targetPayload, targetTail,
    .reference (.control (.condBr (.param 13) ⟨16, []⟩ ⟨10, []⟩)),
    constantRow 14 (-1), returnRow 15, jumpRow ⟨10, []⟩, jumpRow ⟨10, []⟩,
    jumpRow ⟨10, []⟩, jumpRow ⟨10, []⟩,
    .reference (.prim ⟨.makeTuple, [.param 10, .param 12], [13], none⟩), returnRow 14]

private def codeAt31 : LiftSsaExt.Program → Array LiftSsaExt.Block
  | .reference p => (p.blocks 31).map .reference
  | .extended _ code => code 31

private theorem projected_rows : codeAt31 target = targetRows := by
  with_unfolding_all rfl

private theorem target_fetch (pc : Nat) : target.fetch ⟨31, pc⟩ = targetRows[pc]? := by
  rw [← projected_rows]
  generalize target = p
  cases p <;> simp [LiftSsaExt.Program.fetch, codeAt31]

theorem target_sites :
    target.fetch ⟨31, 2⟩ = some targetStart ∧
    target.fetch ⟨31, 4⟩ = some targetHeader ∧
    target.fetch ⟨31, 6⟩ = some targetSkip ∧
    target.fetch ⟨31, 7⟩ = some targetPayload ∧
    target.fetch ⟨31, 8⟩ = some targetTail := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [target_fetch]
  all_goals with_unfolding_all rfl

def targetStep : Step := LiftSsaExt.step ClosureCall.runtime target

section
attribute [local cbv_opaque] targetStep target Prim.eval ClosureCall.runtime atCursor
  header payload payloadWidth payloadEnd startOutcome List.length Nat.sub Nat.beq
attribute [local cbv_eval] List.length_cons List.length_nil
attribute [local cbv_eval] eval_start start_bitstring eval_header eval_skip eval_payload eval_tail eval_move eval_tuple cursor_replace cursor_reds

@[local cbv_eval] private theorem step_at_module
    (pc : Nat) (regs : RegFile) (handlers : List Handler) (caught : Option (Handler × Exception))
    (stack : List Continuation) (process : Process Unit) :
    targetStep ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ =
      match targetRows[pc]? with
      | none => .stuck
      | some block => LiftSsaExt.exec ClosureCall.runtime target ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ block := by
  cases row : targetRows[pc]? with
  | some block =>
    exact LiftSsaExt.step_of_fetch ClosureCall.runtime target ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩
      ((target_fetch pc).trans row)
  | none =>
    have missing := (target_fetch pc).trans row
    unfold targetStep
    generalize target = program at missing ⊢
    cases program with
    | reference code =>
      have empty : (code.blocks 31)[pc]? = none := Option.map_eq_none_iff.mp missing
      simp only [LiftSsaExt.step, FullSsa.step, State.currentModule, empty]
    | extended tables code =>
      change (code 31)[pc]? = none at missing
      simp only [LiftSsaExt.step, State.currentModule, missing]

private def afterStart (bits : BitSlice) (size : FullVal) : State Unit :=
  let state := (initial 0 (.bitstring bits) size).atPc 4
  let regs := (((state.frame.regs.write 4 (.bitstring bits)).write 5 size).write 7 (.matchCtx 0)).write 8 (.int 8)
  { (state.withRegs regs) with process := atCursor (processAt 9) bits 0 }

private def afterHeader (bits : BitSlice) (size : FullVal) : State Unit :=
  let state := (afterStart bits size).atPc 6
  let regs := (state.frame.regs.write 9 (header bits)).write 10 (.int 3)
  { (state.withRegs regs) with process := atCursor (processAt 9) bits 8 }

private def afterPadding (bits : BitSlice) (size : FullVal) : State Unit :=
  let state := (afterHeader bits size).atPc 7
  { state with process := atCursor (processAt 9) bits 11 }

private theorem start_prefix (bits : BitSlice) (size : FullVal) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 4) (initial 0 (.bitstring bits) size) =
      TracedStep.run targetStep fuel (afterStart bits size) := by
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

private theorem header_prefix (bits : BitSlice) (size : FullVal)
    (enough : 8 ≤ bits.bits.length) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 6) (initial 0 (.bitstring bits) size) =
      TracedStep.run targetStep fuel (afterHeader bits size) := by
  refine (start_prefix bits size (fuel + 2)).trans ?_
  conv_lhs => cbv
  simp only [enough, ite_true]
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

private theorem pad_prefix (bits : BitSlice) (size : FullVal)
    (enough : 11 ≤ bits.bits.length) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 7) (initial 0 (.bitstring bits) size) =
      TracedStep.run targetStep fuel (afterPadding bits size) := by
  refine (header_prefix bits size (by omega) (fuel + 1)).trans ?_
  conv_lhs => cbv
  simp only [enough, ite_true]
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

theorem target_padding (bits : BitSlice) (size : FullVal) (enough : 11 ≤ bits.bits.length) :
    AtPayload targetStep 7 7 4 9 (initial 0 (.bitstring bits) size) bits :=
  ⟨afterPadding bits size, pad_prefix bits size enough 0, rfl, rfl, rfl, rfl⟩

private theorem eval_target_tail (process : Process Unit) (bits : BitSlice) (position : Nat) :
    (Prim.bsTestTail 0).eval ClosureCall.runtime 31 (atCursor process bits position) [.matchCtx 0] =
      .values [.bool (Nat.sub bits.bits.length position == 0)] (atCursor process bits position) := by
  exact Prim.eval_bsTestTail_live ClosureCall.runtime 31 (ctx := ⟨bits, position⟩) rfl

private theorem target_bits (bits : BitSlice) (size : FullVal) :
    TracedStep.run targetStep 14 (initial 0 (.bitstring bits) size) =
      returned (expected (.bitstring bits) size) := by
  by_cases prefixFits : 11 ≤ bits.bits.length
  · rw [pad_prefix bits size prefixFits 7]
    by_cases fullPayload : payloadWidth bits size = some (bits.bits.length - 11)
    · have within : 11 + (bits.bits.length - 11) ≤ bits.bits.length := by omega
      have done : Nat.sub bits.bits.length (payloadEnd (Nat.sub bits.bits.length 11)) = 0 := by
        change bits.bits.length - (11 + (bits.bits.length - 11)) = 0
        omega
      conv_lhs => cbv
      simp only [fullPayload, within, ite_true]
      conv_lhs => cbv
      simp only [eval_target_tail, done]
      conv_lhs => cbv
      simp only [expected, prefixFits, fullPayload, and_self, ite_true, payload_exact, acceptedValue, returned]
    · cases width : payloadWidth bits size with
      | none =>
        conv_lhs => cbv
        simp only [width]
        conv_lhs => cbv
        simp only [expected, prefixFits, fullPayload, and_false, ite_false, returned, rejectedValue]
      | some n =>
        by_cases within : 11 + n ≤ bits.bits.length
        · have tail : Nat.sub bits.bits.length (payloadEnd n) ≠ 0 := by
            change bits.bits.length - (11 + n) ≠ 0
            intro zero
            apply fullPayload
            rw [width]
            congr 1
            omega
          conv_lhs => cbv
          simp only [width, within, ite_true]
          conv_lhs => cbv
          have mismatch : (Nat.sub bits.bits.length (payloadEnd n) == 0) = false := by
            simp
            exact tail
          simp only [eval_target_tail, mismatch]
          conv_lhs => cbv
          simp only [expected, prefixFits, fullPayload, and_false, ite_false, returned, rejectedValue]
        · conv_lhs => cbv
          simp only [width, within, ite_false]
          conv_lhs => cbv
          simp only [expected, prefixFits, fullPayload, and_false, ite_false, returned, rejectedValue]
  · by_cases hasHeader : 8 ≤ bits.bits.length
    · rw [header_prefix bits size hasHeader 8]
      conv_lhs => cbv
      simp only [prefixFits, ite_false]
      conv_lhs => cbv
      simp only [expected, prefixFits, false_and, ite_false, returned, rejectedValue]
    · rw [start_prefix bits size 10]
      conv_lhs => cbv
      simp only [hasHeader, ite_false]
      conv_lhs => cbv
      simp only [expected, prefixFits, false_and, ite_false, returned, rejectedValue]

private theorem target_nonbit (input size : FullVal) (nonbit : isBitstring input = false) :
    TracedStep.run targetStep 14 (initial 0 input size) = returned (expected input size) := by
  conv_lhs => cbv
  simp only [start_reject _ _ nonbit]
  conv_lhs => cbv
  rw [expected_nonbit input size nonbit]
  with_unfolding_all rfl

theorem target_run (input size : FullVal) :
    TracedStep.run targetStep 14 (initial 0 input size) = returned (expected input size) := by
  cases input
  case bitstring bits => exact target_bits bits size
  all_goals exact target_nonbit _ size rfl

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryHeaderSlice
