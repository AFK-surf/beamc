import BeamcProofs.Sim.BeamToSsa.LiftTryClosureSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure

open Spec FullMachine BeamcCore.Lift

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

section
attribute [local cbv_opaque] sourceStep sourceTables
attribute [local cbv_eval] source_lambda

@[local cbv_eval] private theorem step_at_module (raises : Bool) (table : ssa.atoms.AtomTable)
    (pc : Nat) (regs : RegFile) (handlers : List Handler) (caught : Option (Handler × Exception))
    (stack : List Continuation) (process : Process Unit) :
    sourceStep raises table ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ =
    LiftGuard.sourceStep ClosureCall.runtime
      (.extended (sourceTables raises table) (fun _ => sourceRows raises))
      ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ := by
  have extended : ∃ tables code, source raises table = .extended tables code := by
    unfold source LiftSourceNames.canonicalModules
    exact ⟨_, _, rfl⟩
  obtain ⟨tables, code, projected⟩ := extended
  have rows := source_rows raises table pc
  rw [projected] at rows
  change (code 31)[pc]? = (sourceRows raises)[pc]? at rows
  rw [sourceStep, sourceTables, projected]
  simp only [LiftGuard.SourceProgram.tables, LiftGuard.sourceStep, State.currentModule, rows]

private def enteredState (capture saved : Int) : State Unit :=
  let start := initial 2 capture saved
  let regs := (start.frame.regs.write 1024 (.int saved)).write 0
    (.fn (.local 31 1 0) [.int capture])
  let caller : Continuation := ⟨⟨⟨31, 8⟩, regs, [sourceHandler], none⟩, 0, none, none⟩
  { State.initial ⟨31, 18⟩ { start.process with reds := 9 } [.int capture] with stack := [caller] }

/-- Reuse the actual call prefix for every checkpoint and both outcomes. -/
private theorem call_prefix (raises : Bool) (table : ssa.atoms.AtomTable) (capture saved : Int) (remaining : Nat) :
    TracedStep.run (sourceStep raises table) (remaining + 6) (initial 2 capture saved) =
      let rest := TracedStep.run (sourceStep raises table) remaining (enteredState capture saved)
      (callTrace ++ rest.1, rest.2) := by
  conv_lhs => cbv
  conv_rhs => cbv

theorem source_enters (raises : Bool) (table : ssa.atoms.AtomTable) (capture saved : Int) :
    Entered (sourceStep raises table) 6 2 18 8 1024 sourceHandler capture saved :=
  ⟨enteredState capture saved, call_prefix raises table capture saved 0, rfl, rfl, rfl, rfl, rfl⟩

theorem source_unwinds (table : ssa.atoms.AtomTable) (capture saved : Int) :
    AtCaller (sourceStep true table) 8 2 11 capture saved
      (some (sourceHandler, badmatch capture)) [(1024, .int saved)] := by
  exact ⟨_, (call_prefix true table capture saved 2).trans (by
    conv_lhs => cbv
    with_unfolding_all rfl), rfl, rfl, rfl, rfl, rfl⟩

theorem source_lands (table : ssa.atoms.AtomTable) (capture saved : Int) :
    AtCaller (sourceStep true table) 10 2 13 capture saved none
      ((1024, .int saved) :: exceptionSlots 0 1 2 capture) := by
  exact ⟨_, (call_prefix true table capture saved 4).trans (by
    conv_lhs => cbv
    with_unfolding_all rfl), rfl, rfl, rfl, rfl, rfl⟩

theorem source_resumes (table : ssa.atoms.AtomTable) (capture saved : Int) :
    AtCaller (sourceStep false table) 9 2 9 capture saved none [(0, .int capture), (1024, .int saved)] := by
  exact ⟨_, (call_prefix false table capture saved 3).trans (by
    conv_lhs => cbv
    with_unfolding_all rfl), rfl, rfl, rfl, rfl, rfl⟩

theorem source_returns (raises : Bool) (table : ssa.atoms.AtomTable) (capture saved : Int) :
    TracedStep.run (sourceStep raises table) (if raises then 13 else 11) (initial 2 capture saved) =
      result raises capture saved := by
  cases raises
  · refine (call_prefix false table capture saved 5).trans ?_
    conv_lhs => cbv
    with_unfolding_all rfl
  · refine (call_prefix true table capture saved 7).trans ?_
    conv_lhs => cbv
    with_unfolding_all rfl

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure
