import BeamcProofs.Sim.BeamToSsa.LiftTryClosureSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure

open Spec FullMachine BeamcCore.Opt BeamcCore.Lift

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

def target (raises : Bool) : LiftSsaExt.Program :=
  (LiftSsaExt.program (compiledProgram raises) ClosureCall.external).get
    (by cases raises <;> with_unfolding_all rfl)

theorem target_projected (raises : Bool) :
    LiftSsaExt.program (compiledProgram raises) ClosureCall.external = some (target raises) := by
  cases raises <;> with_unfolding_all rfl

theorem target_linked (raises : Bool) :
    (target raises).tables.exports 31 32 2 = .function 0 ∧
    (target raises).fetch ⟨31, 3⟩ = some (.caughtCall (.callClosure (.param 9) [] (.keep 9)) ⟨8, .tryHandler⟩) ∧
    (target raises).fetch ⟨31, 5⟩ = some (.landing .tryHandler [10, 11, 12]) := by
  cases raises <;> exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

def targetHandler : Handler := ⟨0, 8, .tryHandler⟩

def targetStep (raises : Bool) : Step := LiftSsaExt.step ClosureCall.runtime (target raises)

theorem target_enters (raises : Bool) (capture saved : Int) :
    Entered (targetStep raises) 4 0 9 4 5 targetHandler capture saved := by
  cases raises <;> exact ⟨_, by
    conv_lhs => cbv
    with_unfolding_all rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem target_unwinds (capture saved : Int) :
    AtCaller (targetStep true) 9 0 8 capture saved
      (some (targetHandler, badmatch capture)) [(5, .int saved)] := by
  exact ⟨_, by
    conv_lhs => cbv
    with_unfolding_all rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem target_crosses_edge (capture saved : Int) :
    AtCaller (targetStep true) 10 0 5 capture saved
      (some (targetHandler, badmatch capture)) [(6, .int saved)] := by
  exact ⟨_, by
    conv_lhs => cbv
    with_unfolding_all rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem target_lands (capture saved : Int) :
    AtCaller (targetStep true) 11 0 6 capture saved none
      ((6, .int saved) :: exceptionSlots 10 11 12 capture) := by
  exact ⟨_, by
    conv_lhs => cbv
    with_unfolding_all rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem target_resumes (capture saved : Int) :
    AtCaller (targetStep false) 7 0 4 capture saved none [(9, .int capture), (5, .int saved)] := by
  exact ⟨_, by
    conv_lhs => cbv
    with_unfolding_all rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem target_returns (raises : Bool) (capture saved : Int) :
    TracedStep.run (targetStep raises) (if raises then 13 else 8) (initial 0 capture saved) =
      result raises capture saved := by
  cases raises <;> (conv_lhs => cbv) <;> with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure
