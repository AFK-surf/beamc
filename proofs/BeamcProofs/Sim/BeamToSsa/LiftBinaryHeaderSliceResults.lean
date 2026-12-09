import BeamcProofs.Sim.BeamToSsa.LiftClosureTrace

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryHeaderSlice

open Spec FullMachine

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

/-- The parser consumes eight header bits and three padding bits before
interpreting a payload size in bytes. An `all` size requires byte alignment. -/
def payloadWidth (bits : BitSlice) (size : FullVal) : Option Nat :=
  match size with
  | .atom atom =>
    if atom = 28 ∧ (bits.bits.length - 11) % 8 = 0 then some (bits.bits.length - 11) else none
  | _ => segmentWidth size 8

def payloadEnd (width : Nat) : Nat := 11 + width

def header (bits : BitSlice) : FullVal := .int ((BitSlice.mk (bits.bits.take 8)).integer .big false)

def payload (bits : BitSlice) (width : Nat) : FullVal :=
  .bitstring ⟨(bits.bits.drop 11).take width⟩

def acceptedValue (bits : BitSlice) : FullVal :=
  .tuple [header bits, .bitstring ⟨bits.bits.drop 11⟩]

def rejectedValue : FullVal := .int (-1)

def expected (input size : FullVal) : FullVal :=
  match input with
  | .bitstring bits =>
    if 11 ≤ bits.bits.length ∧ payloadWidth bits size = some (bits.bits.length - 11) then
      acceptedValue bits
    else rejectedValue
  | _ => rejectedValue

def atCursor (process : Process Unit) (bits : BitSlice) (position : Nat) : Process Unit :=
  { process with heap := #[⟨bits, position⟩] }

private def failed (process : Process Unit) : PrimOutcome Unit :=
  .failed ⟨.error, .atom atomBadarg, .nil⟩ process

section
attribute [local cbv_opaque] Nat.mod List.length BitSlice.integer segmentWidth
@[local cbv_eval] private theorem header_width : segmentWidth (.int 8) 1 = some 8 := by
  unfold segmentWidth
  decide

@[local cbv_eval] private theorem pad_width : segmentWidth (.int 3) 1 = some 3 := by
  unfold segmentWidth
  decide

theorem eval_header (process : Process Unit) (bits : BitSlice) :
    (Prim.bsGetInteger 1 .big false).eval ClosureCall.runtime 31 (atCursor process bits 0)
      [.matchCtx 0, .int 8] =
      if 8 ≤ bits.bits.length then .values [header bits] (atCursor process bits 8)
      else failed (atCursor process bits 0) := by
  conv_lhs => cbv
  by_cases long : 8 ≤ bits.bits.length <;> simp only [long, ite_true, ite_false]
  all_goals with_unfolding_all rfl

theorem eval_skip (process : Process Unit) (bits : BitSlice) :
    (Prim.bsSkip 1).eval ClosureCall.runtime 31 (atCursor process bits 8) [.matchCtx 0, .int 3] =
      if 11 ≤ bits.bits.length then .values [] (atCursor process bits 11)
      else failed (atCursor process bits 8) := by
  conv_lhs => cbv
  by_cases long : 11 ≤ bits.bits.length <;> simp only [long, ite_true, ite_false]
  all_goals with_unfolding_all rfl

theorem eval_payload (process : Process Unit) (bits : BitSlice) (size : FullVal) :
    (Prim.bsGetBinary 8).eval ClosureCall.runtime 31 (atCursor process bits 11) [.matchCtx 0, size] =
      match payloadWidth bits size with
      | some width =>
        if 11 + width ≤ bits.bits.length then
          .values [payload bits width] (atCursor process bits (payloadEnd width))
        else failed (atCursor process bits 11)
      | none => failed (atCursor process bits 11) := by
  conv_lhs => cbv
  change (match (payloadWidth bits size).bind (MatchCtx.take ⟨bits, 11⟩) with
    | some (part, next) =>
      PrimOutcome.values [.bitstring part] { atCursor process bits 11 with heap := #[next] }
    | none => failed (atCursor process bits 11)) = _
  cases payloadWidth bits size with
  | none => rfl
  | some width =>
    by_cases enough : 11 + width ≤ bits.bits.length <;>
      simp only [Option.bind_some, MatchCtx.take, BitSlice.extract, enough, ite_true, ite_false]
    all_goals with_unfolding_all rfl

attribute [local cbv_opaque] Nat.sub Nat.beq

theorem eval_tail (process : Process Unit) (bits : BitSlice) (position : Nat) :
    (Prim.bsEnsure 0 none).eval ClosureCall.runtime 31 (atCursor process bits position) [.matchCtx 0] =
      if bits.bits.length - position = 0 then .values [] (atCursor process bits position)
      else failed (atCursor process bits position) := by
  conv_lhs => cbv
  conv_rhs => cbv
  simp only [Nat.beq_eq]
  by_cases done : Nat.sub bits.bits.length position = 0 <;> simp only [done, ite_true, ite_false]
  all_goals with_unfolding_all rfl

end

theorem cursor_replace (process : Process Unit) (bits : BitSlice) (before after : Nat) :
    atCursor (atCursor process bits before) bits after = atCursor process bits after := by
  cases process
  rfl

theorem cursor_reds (process : Process Unit) (bits : BitSlice) (position : Nat) :
    (atCursor process bits position).reds = process.reds := rfl

def processAt (reds : Nat) : Process Unit := ⟨⟨0, 0, 1, 0⟩, reds, #[], {}, ()⟩

def isBitstring : FullVal → Bool
  | .bitstring _ => true
  | _ => false

def startOutcome (reds : Nat) : FullVal → PrimOutcome Unit
  | .bitstring bits => .values [.matchCtx 0] (atCursor (processAt reds) bits 0)
  | _ => failed (processAt reds)

theorem eval_start (reds : Nat) (input : FullVal) :
    Prim.bsStartMatch.eval ClosureCall.runtime 31 ⟨⟨0, 0, 1, 0⟩, reds, #[], {}, ()⟩ [input] =
      startOutcome reds input := by
  cases input <;> with_unfolding_all rfl

theorem start_bitstring (reds : Nat) (bits : BitSlice) :
    startOutcome reds (.bitstring bits) = .values [.matchCtx 0] (atCursor (processAt reds) bits 0) := rfl

theorem start_reject (reds : Nat) (input : FullVal) (nonbit : isBitstring input = false) :
    startOutcome reds input = failed (processAt reds) := by
  cases input <;> first | rfl | cases nonbit

theorem expected_nonbit (input size : FullVal) (nonbit : isBitstring input = false) :
    expected input size = rejectedValue := by
  cases input <;> first | rfl | cases nonbit

theorem eval_move (process : Process Unit) (value : FullVal) :
    Prim.move.eval ClosureCall.runtime 31 process [value] = .values [value] process := rfl

theorem eval_tuple (process : Process Unit) (first second : FullVal) :
    Prim.makeTuple.eval ClosureCall.runtime 31 process [first, second] =
      .values [.tuple [first, second]] process := rfl

theorem payload_exact (bits : BitSlice) :
    payload bits (Nat.sub bits.bits.length 11) = .bitstring ⟨bits.bits.drop 11⟩ := by
  change payload bits (bits.bits.length - 11) = _
  unfold payload
  rw [← List.length_drop, List.take_length]

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryHeaderSlice
