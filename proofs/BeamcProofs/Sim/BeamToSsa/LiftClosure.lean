import BeamcProofs.Sim.BeamToSsa.LiftClosureCompile
import BeamcProofs.Sim.BeamToSsa.LiftClosurePrepare
import BeamcProofs.Sim.BeamToSsa.LiftClosureTrace

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ClosureCall

open Aeneas Aeneas.Std Result Spec BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted
open scoped Evaluation

/-- A captured value reaches the real lambda entry and flows back through
the retained caller continuation. The FunT index is renamed using the
prepared production table, and both machines return the caller's tuple. -/
theorem production_captured_closure_returns :
    ∃ table,
      lift_prepare beamProgram = ok (.Ok (planFromAtoms table)) ∧
      lift_program beamProgram = ok (.Ok compiledProgram) ∧
      LiftSourceNames.projectModules linkage (planFromAtoms table) literals = some (decoded table) ∧
      LiftSsaExt.program compiledProgram external funIndex = some target ∧
      (decoded table).2 31 = [(0, 1)] ∧
      (source table).tables.exports 31 32 1 = .function 2 ∧
      target.tables.exports 31 32 1 = .function 0 ∧
      ((source table).tables.funs 31 1).map (fun entry => (entry.pc, entry.signature)) =
        some (9, ⟨0, 1⟩) ∧
      (target.tables.funs 31 1).map (fun entry => (entry.pc, entry.signature)) = some (7, ⟨0, 1⟩) ∧
      ∀ capture : Int,
        Entered (LiftGuard.sourceStep runtime (source table)) 3 2 9 5 capture ∧
        Entered (LiftSsaExt.step runtime target) 4 0 7 4 capture ∧
        TracedStep.run (LiftGuard.sourceStep runtime (decoded table).1) 7 (initial 2 capture) = result 0 capture ∧
        TracedStep.run (LiftGuard.sourceStep runtime (source table)) 7 (initial 2 capture) = result 1 capture ∧
        TracedStep.run (LiftSsaExt.step runtime target) 10 (initial 0 capture) = result 1 capture := by
  obtain ⟨table, ready, names⟩ := prepare
  exact ⟨table, ready, compiles table ready names, source_projected table, target_projected,
    (source_entries table).2.1, (source_entries table).1, target_entries.1,
    (source_entries table).2.2, target_entries.2,
    fun capture => ⟨source_enters table capture, target_enters capture, raw_returns table capture,
      source_returns table capture, target_returns capture⟩⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ClosureCall
