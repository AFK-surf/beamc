import BeamcProofs.Sim.BeamToSsa.LiftBinaryMatchSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryMatch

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

theorem target_entry : target.tables.exports 31 32 1 = .function 0 := by
  with_unfolding_all rfl

def targetStart : LiftSsaExt.Block := .reference (.prim ⟨.bsStartMatch, [.param 3], [4], some 9⟩)
def targetEnsure : LiftSsaExt.Block := .reference (.prim ⟨.bsEnsureAtLeast 8 1 false, [.param 5], [5], none⟩)
def targetBranch : LiftSsaExt.Block := .reference (.control (.condBr (.param 6) ⟨10, []⟩ ⟨7, []⟩))
def targetSeek : LiftSsaExt.Block := .reference (.prim ⟨.bsSetPosition, [.param 5, .param 7], [], none⟩)
def targetTail : LiftSsaExt.Block := .reference (.prim ⟨.bsGetTail, [.param 5], [7], none⟩)

private def jumpRow (edge : FullSsa.Edge) : LiftSsaExt.Block :=
  .reference (.control (.condBr (.constant (.bool true)) edge edge))

def targetFailure : LiftSsaExt.Block := jumpRow ⟨5, []⟩

private def constantRow (slot : Nat) (value : Int) : LiftSsaExt.Block :=
  .reference (.prim ⟨.move, [.constant (.int value)], [slot], none⟩)

private def returnRow (slot : Nat) : LiftSsaExt.Block := .reference (.control (.retMany [.param (slot + 1)]))

private def targetRows : Array LiftSsaExt.Block :=
  #[.reference (.control (.checkReductions 1)), jumpRow ⟨2, [(2, .param 1)]⟩,
    targetStart, targetEnsure, targetBranch, constantRow 8 (-1), returnRow 8, constantRow 9 (-2), returnRow 9,
    targetFailure, constantRow 6 8, targetSeek, targetTail, returnRow 7]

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
    target.fetch ⟨31, 3⟩ = some targetEnsure ∧
    target.fetch ⟨31, 4⟩ = some targetBranch ∧
    target.fetch ⟨31, 9⟩ = some targetFailure ∧
    target.fetch ⟨31, 11⟩ = some targetSeek ∧
    target.fetch ⟨31, 12⟩ = some targetTail :=
  ⟨target_fetch 2, target_fetch 3, target_fetch 4, target_fetch 9, target_fetch 11, target_fetch 12⟩

def targetStep : Step := LiftSsaExt.step ClosureCall.runtime target

section
attribute [local cbv_opaque] targetStep target Nat.mod
@[local cbv_eval] private theorem mod_one (n : Nat) : Nat.mod n 1 = 0 := Nat.mod_one n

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
    obtain ⟨code, projected⟩ : ∃ code, target = .reference code := ⟨_, rfl⟩
    have missing := (target_fetch pc).trans row
    rw [projected] at missing
    have empty : (code.blocks 31)[pc]? = none := Option.map_eq_none_iff.mp missing
    simp only [targetStep, projected, LiftSsaExt.step, FullSsa.step, State.currentModule, empty]

private def beforeStart (value : FullVal) : State Unit :=
  let s := (initial 0 value).atPc 2
  { (s.withRegs (s.frame.regs.write 2 value)) with process := { s.process with reds := 9 } }

private theorem entry_prefix (value : FullVal) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 2) (initial 0 value) =
      TracedStep.run targetStep fuel (beforeStart value) := by
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

private def beforeEnsure (bits : BitSlice) : State Unit :=
  let s := (beforeStart (.bitstring bits)).atPc 3
  { (s.withRegs (s.frame.regs.write 4 (.matchCtx 0))) with process := { s.process with heap := #[⟨bits, 0⟩] } }

private theorem start_prefix (bits : BitSlice) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 3) (initial 0 (.bitstring bits)) =
      TracedStep.run targetStep fuel (beforeEnsure bits) := by
  refine (entry_prefix _ (fuel + 1)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

private def afterSeek (tail : BitSlice) : State Unit :=
  let s := (beforeEnsure (prefixed tail)).atPc 12
  let regs := (s.frame.regs.write 5 (.bool true)).write 6 (.int 8)
  { s.withRegs regs with process := { s.process with heap := #[⟨prefixed tail, 8⟩] } }

private theorem seek_prefix (tail : BitSlice) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 7) (initial 0 (.bitstring (prefixed tail))) =
      TracedStep.run targetStep fuel (afterSeek tail) := by
  refine (start_prefix _ (fuel + 4)).trans ?_
  conv_lhs => cbv
  simp only [mod_one]
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

theorem target_hit (tail : BitSlice) :
    At targetStep 3 0 (.bitstring (prefixed tail)) 3 #[⟨prefixed tail, 0⟩] [(4, some (.matchCtx 0))] ∧
    At targetStep 7 0 (.bitstring (prefixed tail)) 12 #[⟨prefixed tail, 8⟩]
      [(4, some (.matchCtx 0)), (5, some (.bool true))] ∧
    TracedStep.run targetStep 9 (initial 0 (.bitstring (prefixed tail))) = returned (.bitstring tail) := by
  refine ⟨⟨_, start_prefix _ 0, rfl, rfl, rfl⟩, ⟨_, seek_prefix tail 0, rfl, rfl, rfl⟩, (seek_prefix tail 2).trans ?_⟩
  conv_lhs => cbv
  with_unfolding_all rfl

private def failedLength (short : Short) : State Unit :=
  let s := (beforeEnsure short.bits).atPc 7
  s.withRegs (s.frame.regs.write 5 (.bool false))

private theorem short_prefix (short : Short) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 5) (initial 0 (.bitstring short.bits)) =
      TracedStep.run targetStep fuel (failedLength short) := by
  refine (start_prefix _ (fuel + 2)).trans ?_
  cases short
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv
  all_goals with_unfolding_all rfl

theorem target_short (short : Short) :
    At targetStep 5 0 (.bitstring short.bits) 7 #[⟨short.bits, 0⟩]
      [(4, some (.matchCtx 0)), (5, some (.bool false)), (7, none)] ∧
    TracedStep.run targetStep 7 (initial 0 (.bitstring short.bits)) = returned (.int (-2)) := by
  refine ⟨⟨_, short_prefix short 0, rfl, rfl, rfl⟩, (short_prefix short 2).trans ?_⟩
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem nonbit_prefix (value : Int) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 3) (initial 0 (.int value)) =
      TracedStep.run targetStep fuel ((beforeStart (.int value)).atPc 9) := by
  refine (entry_prefix _ (fuel + 1)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv

theorem target_nonbit (value : Int) :
    At targetStep 3 0 (.int value) 9 #[] [(4, none), (5, none)] ∧
    TracedStep.run targetStep 6 (initial 0 (.int value)) = returned (.int (-1)) := by
  refine ⟨⟨_, nonbit_prefix value 0, rfl, rfl, rfl⟩, (nonbit_prefix value 3).trans ?_⟩
  conv_lhs => cbv
  with_unfolding_all rfl

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryMatch
