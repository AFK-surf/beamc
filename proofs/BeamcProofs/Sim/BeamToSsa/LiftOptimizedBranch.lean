import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchBasicReturns
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchAlignment
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchProjection
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchMergeStage
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchLanding
import BeamcProofs.Sim.BeamToSsa.LiftOptimized
import BeamcProofs.Sim.BeamToSsa.LiftBranchCompile
import BeamcProofs.Sim.BeamToSsa.LiftBranchOptimize
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchNative
import BeamcProofs.Sim.BeamToSsa.LiftParallel
import BeamcProofs.Sim.BeamToSsa.LiftStopSites

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch

open Spec FullMachine LiftGuard LiftReverse LiftOptimized
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps Reachable)
open BeamcProofs.Opt.FullPassSound
open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open LiftOptimizedEcho.Fixture
open LiftOptimizedEcho.Fixture.Branch
open LiftOptimizedBranchNative (argument answer)

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftOptimizedBranch (n) : LiftMixed.ProgOf (core n) := ⟨none⟩


/-- The extracted merge substitutes the actual entry argument into the
comparison. Its compacted result changes the standard SSA program that runs
both returns of the same decoded x86 function. -/
theorem production_parameterized_branch_returns :
    ∃ (plan : LiftPlan) (raw : SourceProgram) (ids : LiftSourceNames.ModuleNames),
      lift_prepare beamProgram = ok (.Ok plan) ∧
      lift_program beamProgram = ok (.Ok (core plan.ctx.atoms.names)) ∧
      lift_planned plan 0#usize = ok (.Ok (function, vec [])) ∧
      lift_finish plan (vec [function]) (vec [vec []]) = ok (.Ok (core plan.ctx.atoms.names)) ∧
      function.blocks.val[0].term = .Jump 1#u32 (vec [0#u32]) ∧
      LiftSourceNames.projectModules link plan (fun _ => []) = some (raw, ids) ∧
      LiftSsaExt.program (funIndex := none) (core plan.ctx.atoms.names) external = some (target plan.ctx.atoms.names) ∧
      (∃ facts next, opt.facts.Facts.all_any (core plan.ctx.atoms.names) = ok facts ∧
        opt.fold.canon_cmps (core plan.ctx.atoms.names) 0#usize facts =
          ok (0#u32, core plan.ctx.atoms.names, next)) ∧
      opt.rewrite.merge_blocks function = ok (1#u32, merged) ∧
      opt.rewrite.remove_unreachable merged = ok compacted ∧
      LiftSsaExt.program (funIndex := none) (compactedCore plan.ctx.atoms.names) external = some (compactedLift plan.ctx.atoms.names) ∧
      LiftVertical.Representable (compactedLift plan.ctx.atoms.names) ∧
      optimized plan.ctx.atoms.names ≠ LiftVertical.project (target plan.ctx.atoms.names) ∧
      ProductionPipeline (fun _ => True) (LiftVertical.project (target plan.ctx.atoms.names))
        (optimized plan.ctx.atoms.names) ∧
      ∀ hit, ∃ selected : EndToEnd.TraceSelection
          (x86LTS LiftOptimizedBranchNative.bytes) LiftOptimizedBranchNative.abi runtime
          (x86RedsBackend LiftOptimizedBranchNative.bytes) LiftOptimizedBranchNative.costs
          (SsaToMach.FullTrace.step runtime (optimized plan.ctx.atoms.names) layout),
        let native := LiftOptimizedBranchNative.state hit 0
        selected.represents (ssaState hit 0) native ∧
        EndToEnd.SelectedTrace selected.group selected.stops native [.evReturn (.int (answer hit))] ∧
        (∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel (beamState hit 0)).1 =
          [.evReturn (.int (answer hit))]) ∧
        LiftRename.RenamedObservableRefines ids (EndToEnd.SelectedTrace selected.group selected.stops native)
          (fun trace => ∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel (beamState hit 0)).1 = trace) ∧
        ∀ events, NativeCuts selected native events →
          ∃ states rawEvents, InfiniteRun (sourceStep runtime raw) (beamState hit 0) states rawEvents ∧
            ∀ visible, VisiblePrefix events visible ↔ ∃ original, VisiblePrefix rawEvents original ∧
              LiftRename.trace (LiftRename.forward ids) original = visible := by
  obtain ⟨plan, mc, prepared, planned, finished, modules, contexts, named, names, literals⟩ := compiles
  obtain ⟨raw, ids, projected, _, rows⟩ := rawProjection plan mc modules contexts named
  let atoms := plan.ctx.atoms.names
  have fits : plan.literals.val.length < 2 ^ 32 := by rw [literals]; decide
  have seq := sequential prepared planned finished
  obtain ⟨facts, nextFacts, allAny, compared⟩ := canon atoms
  have pipeline := (checkedPipeline atoms allAny compared (targetProjected atoms)).append
    (.single (branchMergeStage atoms))
  have linked : (LiftVertical.project (target atoms)).RuntimeLinked runtime := by
    right
    change (atoms.val[25]? = some "erlang" ∨ _) ∧ (atoms.val[33]? = some "load_nif" ∨ _)
    rw [show atoms.val = echoAtoms from names]
    exact ⟨.inl rfl, .inl rfl⟩
  have compatible : LiftRename.EncodingCompatible (LiftRename.forward ids) runtime id :=
    LiftRename.RuntimeCompatible.of_constant_waiting _ _ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl)
  refine ⟨plan, raw, ids, prepared, seq, planned, finished, rfl, projected, targetProjected atoms,
    ⟨facts, nextFacts, allAny, compared⟩, mergeProduction, compactProduction,
    compactedProjected atoms, compactedRepresentable atoms,
    optimizedDiffers atoms, pipeline, ?_⟩
  intro hit
  have compare : (argument hit).exactEq (.int 0) = hit := by
    cases hit <;> with_unfolding_all rfl
  let states := afterState runtime process (argument hit) hit
  obtain ⟨steps, done⟩ := afterSteps atoms runtime process (argument hit) hit compare
  have quiet i (inside : i < 3) :
      FullSsa.step runtime (optimized atoms) (states i) = .next [] (states (i + 1)) := by
    rw [steps i inside]
    congr 1
    split <;> rfl
  let selected := LiftOptimizedBranchNative.mergedSelection runtime _ layout hit states quiet done
  obtain ⟨initial, returns⟩ :=
    LiftOptimizedBranchNative.merged_selection_returns runtime _ layout hit states quiet done
  have called : (call hit).entry (LiftVertical.project (target atoms)) = some ⟨31, 0⟩ := by
    with_unfolding_all rfl
  have optimizedCall := (branchEntryEq atoms (call hit)).trans called
  have validCall : (call hit).ValidFor (LiftVertical.project (target atoms)) := by
    intro arg member
    obtain rfl := List.mem_singleton.mp member
    cases hit <;> exact .int _
  have aligned := branchAlignment plan mc literals raw ids rows hit
  obtain ⟨_, _, finite, infinite⟩ := production_optimized_native_refines_raw
    (call := call hit) (foldSites := fun _ => false) (process := process)
    prepared fits seq finished (plannedRow planned) (targetProjected atoms) projected pipeline
    trivial linked validCall called optimizedCall selected initial (representable atoms) aligned compatible
    (sourceCovered rows ids hit)
  refine ⟨selected, initial, returns, ⟨5, ?_⟩, finite, infinite⟩
  obtain ⟨next, stop⟩ := sourceSteps rows hit
  simp only [TracedStep.run, next 0 (by decide), next 1 (by decide), next 2 (by decide), next 3 (by decide), stop,
    List.nil_append]

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch
