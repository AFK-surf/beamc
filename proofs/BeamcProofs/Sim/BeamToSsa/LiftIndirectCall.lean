import BeamcProofs.Sim.BeamToSsa.LiftIndirectCallCompile
import BeamcProofs.Sim.BeamToSsa.LiftIndirectCallPrepare
import BeamcProofs.Sim.BeamToSsa.LiftIndirectCallTarget

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall

open Aeneas Aeneas.Std Result Spec FullMachine BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.program

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- One production export reaches the same non-tail CALL_FUN with a fresh
local closure, a non-function, or an exported function of the wrong arity. -/
theorem production_indirect_call_failures :
    ∃ table, lift_prepare beamProgram = ok (.Ok (planFromAtoms table)) ∧ table.names = ClosureCall.atoms ∧
      lift_program beamProgram = ok (.Ok compiledProgram) ∧
      LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals =
        some (decoded table) ∧
      LiftSsaExt.program compiledProgram ClosureCall.external = some target ∧
      (source table).tables.exports 31 32 2 = .function 2 ∧ (decoded table).2 31 = [(0, 1)] ∧
      target.tables.exports 31 32 2 = .function 0 ∧
      (source table).fetch ⟨31, 3⟩ = some sourceGuard ∧ (source table).fetch ⟨31, 4⟩ = some sourceMake ∧
      (source table).fetch ⟨31, 9⟩ = some sourceCall ∧
      target.fetch ⟨31, 2⟩ = some targetGuard ∧ target.fetch ⟨31, 9⟩ = some targetMake ∧
      target.fetch ⟨31, 5⟩ = some targetCall ∧
      (∀ capture : FullVal,
        entryView (TracedStep.run (sourceStep table) 6 (initial 2 capture .nil)) =
          (callTrace, some (⟨31, 14⟩, some capture, [(⟨31, 10⟩, 0)])) ∧
        entryView (TracedStep.run targetStep 7 (initial 0 capture .nil)) =
          (callTrace, some (⟨31, 11⟩, some capture, [(⟨31, 6⟩, 11)])) ∧
        TracedStep.run (sourceStep table) 10 (initial 2 capture .nil) = returned capture ∧
        TracedStep.run targetStep 13 (initial 0 capture .nil) = returned capture) ∧
      (∀ (capture : FullVal) (value : Int),
        TracedStep.run (sourceStep table) 6 (initial 2 capture (.int value)) = rejected [] (badFun value) ∧
        TracedStep.run targetStep 6 (initial 0 capture (.int value)) = rejected [] (badFun value)) ∧
      (∀ capture : FullVal,
        TracedStep.run (sourceStep table) 6 (initial 2 capture suppliedFun) =
          rejected [.evFunCall (.exported 31 32 2) []] badArity ∧
        TracedStep.run targetStep 6 (initial 0 capture suppliedFun) =
          rejected [.evFunCall (.exported 31 32 2) []] badArity) := by
  obtain ⟨table, ready, names⟩ := prepare
  obtain ⟨exported, funNames⟩ := source_entries table
  obtain ⟨srcGuard, srcMake, srcCall⟩ := source_sites table
  obtain ⟨ssaGuard, ssaMake, ssaCall⟩ := target_sites
  exact ⟨table, ready, names, compiles table ready names, source_projected table, target_projected,
    exported, funNames, target_entry, srcGuard, srcMake, srcCall, ssaGuard, ssaMake, ssaCall,
    fun capture => ⟨source_enters table capture, target_enters capture,
      source_returns table capture, target_returns capture⟩,
    fun capture value => ⟨source_badfun table capture value, target_badfun capture value⟩,
    fun capture => ⟨source_badarity table capture, target_badarity capture⟩⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall
