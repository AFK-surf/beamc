import BeamcProofs.Sim.BeamToSsa.LiftMapExactSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapExact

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

def exceptionTarget : LiftSsaExt.ExceptionTarget := ⟨8, .tryHandler⟩

def targetPut : LiftSsaExt.Block :=
  .caughtPrimitive (.reference .putMapExact) [.param 5, .param 8, .param 6] [8] exceptionTarget

def targetLanding : LiftSsaExt.Block := .landing .tryHandler [9, 10, 11]

private def jumpRow (pc : Nat) (params : List (Nat × FullSsa.Operand)) : LiftSsaExt.Block :=
  let edge : FullSsa.Edge := ⟨pc, params⟩
  .reference (.control (.condBr (.constant (.bool true)) edge edge))

def targetEdge : LiftSsaExt.Block := jumpRow 5 []

private def targetRows : Array LiftSsaExt.Block :=
  #[.reference (.control (.checkReductions 1)), jumpRow 2 [(4, .param 1), (5, .param 2)],
    .reference (.prim ⟨.move, [.constant (.int 10)], [7], none⟩), targetPut,
    .reference (.control (.retMany [.param 9])), targetLanding,
    .reference (.prim ⟨.makeTuple, [.param 10, .param 11], [12], none⟩),
    .reference (.control (.retMany [.param 13])), targetEdge]

private def codeAt31 : LiftSsaExt.Program → Array LiftSsaExt.Block
  | .reference p => (p.blocks 31).map .reference
  | .extended _ code => code 31

/-- Check the emitted module's rows once, then reuse the projection in
execution proofs for every initial value and every checkpoint. -/
private theorem projected_rows : codeAt31 target = targetRows := by
  with_unfolding_all rfl

private theorem target_fetch (pc : Nat) : target.fetch ⟨31, pc⟩ = targetRows[pc]? := by
  rw [← projected_rows]
  generalize target = p
  cases p <;> simp [LiftSsaExt.Program.fetch, codeAt31]

theorem target_sites : target.fetch ⟨31, 3⟩ = some targetPut ∧
    target.fetch ⟨31, 8⟩ = some targetEdge ∧
    target.fetch ⟨31, 5⟩ = some targetLanding :=
  ⟨target_fetch 3, target_fetch 8, target_fetch 5⟩

def targetStep : Step := LiftSsaExt.step ClosureCall.runtime target

section
attribute [local cbv_opaque] targetStep target

@[local cbv_eval] private theorem target_step_at_module
    (pc : Nat) (regs : RegFile) (handlers : List Handler) (caught : Option (Handler × Exception))
    (stack : List Continuation) (process : Process Unit) :
    targetStep ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ =
      match targetRows[pc]? with
      | none => .stuck
      | some block => LiftSsaExt.exec ClosureCall.runtime target ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ block := by
  obtain ⟨tables, code, h⟩ : ∃ tables code, target = .extended tables code := ⟨_, _, rfl⟩
  have rows := projected_rows
  rw [h] at rows
  change code 31 = targetRows at rows
  rw [targetStep, h]
  simp only [LiftSsaExt.step, State.currentModule, rows]
  rfl

private def beforePut (value replacement : FullVal) : State Unit :=
  let s := (initial 0 value replacement).atPc 3
  let regs := ((s.frame.regs.write 4 value).write 5 replacement).write 7 (.int 10)
  { (s.withRegs regs) with process := { s.process with reds := 9 } }

private theorem put_prefix (value replacement : FullVal) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 3) (initial 0 value replacement) =
      TracedStep.run targetStep fuel (beforePut value replacement) := by
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

private def updated (old replacement other : FullVal) : State Unit :=
  let s := (beforePut (original old other) replacement).atPc 4
  s.withRegs (s.frame.regs.write 8 (original replacement other))

private theorem update_prefix (old replacement other : FullVal) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 4) (initial 0 (original old other) replacement) =
      TracedStep.run targetStep fuel (updated old replacement other) := by
  refine (put_prefix _ replacement (fuel + 1)).trans ?_
  conv_lhs => cbv
  conv_rhs => cbv
  with_unfolding_all rfl

theorem target_normal (old replacement other : FullVal) :
    At targetStep 4 0 (original old other) replacement 4 [] none [(8, some (original replacement other))] ∧
    TracedStep.run targetStep 5 (initial 0 (original old other) replacement) =
      returned (original replacement other) := by
  refine ⟨⟨_, update_prefix old replacement other 0, rfl, rfl, rfl, rfl⟩,
    (update_prefix old replacement other 1).trans ?_⟩
  conv_lhs => cbv
  with_unfolding_all rfl

private def pending (failure : Failure) (replacement : FullVal) : State Unit :=
  let s := (beforePut failure.value replacement).atPc 8
  { s with frame := { s.frame with caught := some (exceptionTarget.handler, failure.exception) } }

private theorem failure_prefix (failure : Failure) (replacement : FullVal) (fuel : Nat) :
    TracedStep.run targetStep (fuel + 4) (initial 0 failure.value replacement) =
      TracedStep.run targetStep fuel (pending failure replacement) := by
  refine (put_prefix _ replacement (fuel + 1)).trans ?_
  cases failure
  all_goals conv_lhs => cbv
  all_goals conv_rhs => cbv

private def atReader (failure : Failure) (replacement : FullVal) : State Unit :=
  let s := (pending failure replacement).atPc 5
  { s with process := { s.process with reds := 8 } }

private def landed (failure : Failure) (replacement : FullVal) : State Unit :=
  let s := (atReader failure replacement).atPc 6
  let regs := ((s.frame.regs.write 9 (.atom 3)).write 10 failure.exception.reason).write 11 (.rawStacktrace .error .nil)
  { s with frame := { s.frame with regs := regs, caught := none } }

private theorem takes_edge (failure : Failure) (replacement : FullVal) :
    targetStep (pending failure replacement) = .next [] (atReader failure replacement) := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem reads_exception (failure : Failure) (replacement : FullVal) :
    targetStep (atReader failure replacement) = .next [] (landed failure replacement) := by
  cases failure
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem returns_exception (failure : Failure) (replacement : FullVal) :
    TracedStep.run targetStep 2 (landed failure replacement) = returned failure.answer := by
  cases failure
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem target_caught (failure : Failure) (replacement : FullVal) :
    At targetStep 4 0 failure.value replacement 8 [] (some (exceptionTarget.handler, failure.exception)) [(8, none)] ∧
    At targetStep 5 0 failure.value replacement 5 [] (some (exceptionTarget.handler, failure.exception)) [(8, none)] ∧
    At targetStep 6 0 failure.value replacement 6 [] none
      [(9, some (.atom 3)), (10, some failure.exception.reason), (11, some (.rawStacktrace .error .nil))] ∧
    TracedStep.run targetStep 8 (initial 0 failure.value replacement) = returned failure.answer := by
  refine ⟨⟨_, failure_prefix failure replacement 0, rfl, rfl, rfl, rfl⟩,
    ⟨atReader failure replacement, (failure_prefix failure replacement 1).trans ?_, rfl, rfl, rfl, rfl⟩,
    ⟨landed failure replacement, (failure_prefix failure replacement 2).trans ?_, rfl, rfl, rfl, rfl⟩,
    (failure_prefix failure replacement 4).trans ?_⟩
  · simp only [TracedStep.run, takes_edge, List.nil_append]
  · simp only [TracedStep.run, takes_edge, reads_exception, List.nil_append]
  · have runEdge (fuel : Nat) :
        TracedStep.run targetStep (fuel + 1) (pending failure replacement) =
          TracedStep.run targetStep fuel (atReader failure replacement) := by
      simp only [TracedStep.run, takes_edge, List.nil_append]
    have runReader (fuel : Nat) :
        TracedStep.run targetStep (fuel + 1) (atReader failure replacement) =
          TracedStep.run targetStep fuel (landed failure replacement) := by
      simp only [TracedStep.run, reads_exception, List.nil_append]
    exact (runEdge 3).trans ((runReader 2).trans (returns_exception failure replacement))

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapExact
