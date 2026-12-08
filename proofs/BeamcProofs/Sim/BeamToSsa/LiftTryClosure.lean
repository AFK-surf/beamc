import BeamcProofs.Sim.BeamToSsa.LiftTryClosureCompile
import BeamcProofs.Sim.BeamToSsa.LiftTryClosurePrepare
import BeamcProofs.Sim.BeamToSsa.LiftTryClosureSourceExecution
import BeamcProofs.Sim.BeamToSsa.LiftTryClosureTrace

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure

open Aeneas.Std Result Spec BeamcCore.Lift
open BeamcCore.Lift.ssa.program

/-- The two fixtures share the same protected caller and differ only in the
lambda's final instruction. The checks cover the unwind and the ordinary
return from the extracted program, with independent captured and saved inputs. -/
theorem production_try_closure (raises : Bool) :
    ∃ table,
      lift_prepare (beamProgram raises) = ok (.Ok (planFromAtoms raises table)) ∧
      lift_program (beamProgram raises) = ok (.Ok (compiledProgram raises)) ∧
      LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms raises table) ClosureCall.literals =
        some (decoded raises table) ∧
      LiftSsaExt.program (compiledProgram raises) ClosureCall.external = some (target raises) ∧
      (decoded raises table).2 31 = [(0, 1)] ∧
      (source raises table).tables.exports 31 32 2 = .function 2 ∧
      (target raises).tables.exports 31 32 2 = .function 0 ∧
      (target raises).fetch ⟨31, 3⟩ =
        some (.caughtCall (.callClosure (.param 9) [] (.keep 9)) ⟨8, .tryHandler⟩) ∧
      (target raises).fetch ⟨31, 5⟩ = some (.landing .tryHandler [10, 11, 12]) ∧
      ∀ capture saved : Int,
        Entered (sourceStep raises table) 6 2 18 8 1024 sourceHandler capture saved ∧
        Entered (targetStep raises) 4 0 9 4 5 targetHandler capture saved ∧
        (if raises then
          AtCaller (sourceStep true table) 8 2 11 capture saved
            (some (sourceHandler, badmatch capture)) [(1024, .int saved)] ∧
          AtCaller (targetStep true) 9 0 8 capture saved
            (some (targetHandler, badmatch capture)) [(5, .int saved)] ∧
          AtCaller (targetStep true) 10 0 5 capture saved
            (some (targetHandler, badmatch capture)) [(6, .int saved)] ∧
          AtCaller (sourceStep true table) 10 2 13 capture saved none
            ((1024, .int saved) :: exceptionSlots 0 1 2 capture) ∧
          AtCaller (targetStep true) 11 0 6 capture saved none
            ((6, .int saved) :: exceptionSlots 10 11 12 capture)
        else
          AtCaller (sourceStep false table) 9 2 9 capture saved none [(0, .int capture), (1024, .int saved)] ∧
          AtCaller (targetStep false) 7 0 4 capture saved none [(9, .int capture), (5, .int saved)]) ∧
        TracedStep.run (sourceStep raises table) (if raises then 13 else 11) (initial 2 capture saved) =
          result raises capture saved ∧
        TracedStep.run (targetStep raises) (if raises then 13 else 8) (initial 0 capture saved) =
          result raises capture saved := by
  obtain ⟨table, ready, names⟩ := prepare raises
  obtain ⟨sourceExport, canonical⟩ := source_linked raises table
  obtain ⟨targetExport, callSite, landing⟩ := target_linked raises
  refine ⟨table, ready, compiles raises table ready names, source_projected raises table,
    target_projected raises, canonical, sourceExport, targetExport, callSite, landing, ?_⟩
  intro capture saved
  refine ⟨source_enters raises table capture saved, target_enters raises capture saved, ?_,
    source_returns raises table capture saved, target_returns raises capture saved⟩
  cases raises
  · exact ⟨source_resumes table capture saved, target_resumes capture saved⟩
  · exact ⟨source_unwinds table capture saved, target_unwinds capture saved,
      target_crosses_edge capture saved, source_lands table capture saved, target_lands capture saved⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure
