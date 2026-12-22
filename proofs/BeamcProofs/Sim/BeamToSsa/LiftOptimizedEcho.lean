import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoMergedWitness
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoMergedSelection
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoNative
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoMerge
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoMergeStage
import BeamcProofs.Sim.BeamToSsa.LiftOptimized
import BeamcProofs.Sim.BeamToSsa.LiftEchoCompile
import BeamcProofs.Sim.BeamToSsa.LiftEchoFixtureEmission
import BeamcProofs.Sim.BeamToSsa.LiftParallel
import BeamcProofs.Sim.BeamToSsa.LiftStopSites

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho

open Spec FullMachine LiftGuard Fixture
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps Reachable)
open LiftReverse LiftOptimized
open BeamcProofs.Opt.FullPassSound
open Aeneas Aeneas.Std BeamcCore.Opt Result beamc_core
open BeamcCore.Lift.ssa.program

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftOptimizedEcho (n) : LiftMixed.ProgOf (echoCore n) := ⟨none⟩

/-- The same exported identity function is lifted by both production entries,
traversed by comparison canonicalization, and selected to a decoded x86
reduction check, jump and return. The target returns the encoded argument,
and every selected finite trace is matched by the raw BEAM execution.
The second witness runs the extracted block merge after canonicalization. -/
theorem production_echo_returns :
    ∃ (plan : LiftPlan) (raw : SourceProgram) (ids : LiftSourceNames.ModuleNames)
      (target : LiftSsaExt.Program)
      (selection : EndToEnd.TraceSelection (x86LTS echoBytes) echoAbi echoRuntime
        (x86RedsBackend echoBytes) echoCosts
        (SsaToMach.FullTrace.step echoRuntime (echoProgram plan.ctx.atoms.names) echoLayout)),
      lift_prepare input = ok (.Ok plan) ∧
      lift_program input = ok (.Ok (echoCore plan.ctx.atoms.names)) ∧
      lift_planned plan 0#usize = ok (.Ok (echoFn, vec [])) ∧
      lift_finish plan (vec [echoFn]) (vec [vec []]) = ok (.Ok (echoCore plan.ctx.atoms.names)) ∧
      LiftSourceNames.projectModules echoLink plan (fun _ => []) = some (raw, ids) ∧
      raw.tables.exports 31 32 1 = .function 2 ∧
      echoLink.names = plan.ctx.atoms.names.val ∧
      LiftSsaExt.program (funIndex := none) (echoCore plan.ctx.atoms.names) external = some target ∧
      LiftVertical.Representable target ∧ LiftVertical.project target = echoProgram plan.ctx.atoms.names ∧
      opt.facts.Facts.all_any (echoCore plan.ctx.atoms.names) = ok seedFacts ∧
      opt.fold.canon_cmps (echoCore plan.ctx.atoms.names) 0#usize seedFacts =
        ok (0#u32, echoCore plan.ctx.atoms.names, seedFacts) ∧
      ProductionPipeline (fun _ => True) (LiftVertical.project target) (echoProgram plan.ctx.atoms.names) ∧
      echoCall.entry (echoProgram plan.ctx.atoms.names) = some ⟨31, 0⟩ ∧
      selection.represents echoSSAStart echoStart ∧
      EndToEnd.SelectedTrace selection.group selection.stops echoStart [.evReturn (.int 27)] ∧
      LiftRename.RenamedObservableRefines ids (EndToEnd.SelectedTrace selection.group selection.stops echoStart)
        (fun trace => ∃ fuel, (TracedStep.run (sourceStep echoRuntime raw) fuel echoSourceStart).1 = trace) ∧
      (∀ events, NativeCuts selection echoStart events →
        ∃ rawStates rawEvents, InfiniteRun (sourceStep echoRuntime raw) echoSourceStart rawStates rawEvents ∧
          ∀ visible, VisiblePrefix events visible ↔ ∃ original, VisiblePrefix rawEvents original ∧
            LiftRename.trace (LiftRename.forward ids) original = visible) ∧
      MergedEchoWitness plan.ctx.atoms.names raw ids target := by
  obtain ⟨plan, mc, prepared, planned, finished, moduleAt, ctx, named, names, literals⟩ := echoCompiles
  obtain ⟨raw, ids, projected, exported, sourceRows⟩ := echoRawProjection plan mc moduleAt ctx named
  let atoms := plan.ctx.atoms.names
  obtain ⟨debit, branch, returned⟩ := echoSteps atoms
  let target := echoTarget atoms
  have targetProjected : LiftSsaExt.program (funIndex := none) (echoCore atoms) external = some target :=
    LiftSsaExt.program_reference (projectEcho atoms)
  have representable : LiftVertical.Representable target :=
    LiftVertical.reference_representable _
  obtain ⟨allAny, optimized⟩ := echo_opt atoms
  have pipeline : ProductionPipeline (fun _ => True) (LiftVertical.project target) (echoProgram atoms) :=
    .single (.ofIdentity _ rfl)
  let selection := echoSelection debit branch returned
  have initial : selection.represents echoSSAStart echoStart := .inl ⟨rfl, rfl⟩
  have called : echoCall.entry (echoProgram atoms) = some ⟨31, 0⟩ := by with_unfolding_all rfl
  have validCall : echoCall.ValidFor (echoProgram atoms) := by
    intro arg member
    obtain rfl : arg = .int 27 := List.mem_singleton.mp member
    exact .int 27
  have linked : (echoProgram atoms).RuntimeLinked echoRuntime := by
    right
    have table := (CoreToFullSsa.program_tables (projectEcho atoms)).1
    simp only [FullSsa.Program.LoaderAtomsAgree, FullSsa.AtomIdAgrees, table]
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · change atoms.val[25]? = some "erlang"
      rw [show atoms.val = echoAtoms from names]
      rfl
    · change atoms.val[33]? = some "load_nif"
      rw [show atoms.val = echoAtoms from names]
      rfl
  have fits : plan.literals.val.length < 2 ^ 32 := by rw [literals]; decide
  have sequential := echoSequential prepared planned finished
  have compatible : LiftRename.EncodingCompatible (LiftRename.forward ids) echoRuntime id :=
    LiftRename.RuntimeCompatible.of_constant_waiting _ _ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl)
  have aligned := echoAlignment atoms raw ids sourceRows (echoBodySite plan mc literals)
  obtain ⟨_, _, finite, infinite⟩ := production_optimized_native_refines_raw
    (call := echoCall) (foldSites := fun _ => false) (process := echoProcess)
    prepared fits sequential finished (echoPlannedRow planned) targetProjected projected pipeline
    trivial linked validCall called called selection initial representable aligned compatible
    (echoSourceCovered sourceRows ids)
  refine ⟨plan, raw, ids, target, selection, prepared, sequential, planned, finished, projected, exported,
    names.symm, targetProjected, representable, rfl, allAny, optimized, pipeline, called, initial, ?_, finite,
    infinite, ?_⟩
  · exact .step (first := []) (t := echoMiddle) ⟨rfl, .inl ⟨rfl, rfl⟩⟩
      (.step (first := []) (t := echoReady) ⟨rfl, .inr ⟨rfl, rfl⟩⟩
        (.final (final := .returned (.int 27)) ⟨rfl, rfl, rfl⟩))
  · have mergedPipeline := pipeline.append (.single (echoMergeStage atoms))
    obtain ⟨mergedDebit, mergedReturn, _⟩ := echoMergedSteps atoms echoRuntime echoProcess (.int 27)
    let selected := echoMergedSelection mergedDebit mergedReturn
    have started : selected.represents echoSSAStart echoStart := .inl ⟨rfl, rfl⟩
    have calledMerged := (mergedEntry atoms echoCall).trans called
    obtain ⟨_, _, finiteMerged, infiniteMerged⟩ := production_optimized_native_refines_raw
      (call := echoCall) (foldSites := fun _ => false) (process := echoProcess)
      prepared fits sequential finished (echoPlannedRow planned) targetProjected projected mergedPipeline
      trivial linked validCall called calledMerged selected started representable aligned compatible
      (echoSourceCovered sourceRows ids)
    refine ⟨echo_merge, projectMerged atoms, echoMergedDiffers atoms, mergedPipeline,
      selected, started, ?_, finiteMerged, infiniteMerged⟩
    exact .step (first := []) (t := echoMiddle) ⟨rfl, rfl, rfl⟩
      (.final (final := .returned (.int 27)) ⟨rfl, rfl, rfl⟩)

/-- **The echo lift hop on the production run** (R10 witness of `LiftResumable.ResumableCoverage`,
unconditional). The module is a hand-written fixture (`LiftFixtureData.fixture`, not decoded from
`.beam` bytes); `lift_prepare`, `lift_program`, compaction and `projectModules` are the production
extracted functions. For the plan `lift_prepare` computes, whose `lift_program` output is
`echoCore`, and the source its projection gives, quiet prefixes from the source entry `echoSourceStart` and the
target entry `echoSSAStart` reach a pair from which the lifted echo function refines its BEAM
source as a `ResumableHop` (`echoResumableHop`, with the rows and the body site discharged by
`echoRawProjection` and `echoBodySite`). -/
theorem production_echo_resumableHop :
    ∃ (plan : LiftPlan) (raw : SourceProgram) (ids : LiftSourceNames.ModuleNames),
      lift_prepare input = ok (.Ok plan) ∧
      lift_program input = ok (.Ok (echoCore plan.ctx.atoms.names)) ∧
      LiftSourceNames.projectModules echoLink plan (fun _ => []) = some (raw, ids) ∧
      ∃ s t ns nt sourceEvents targetEvents,
        Segment (sourceStep echoRuntime (echoFolded raw ids)) echoSourceStart ns sourceEvents s ∧
        eraseInternalEvents sourceEvents = [] ∧
        Segment (LiftSsaExt.step echoRuntime (echoTarget plan.ctx.atoms.names)) echoSSAStart nt
          targetEvents t ∧
        eraseInternalEvents targetEvents = [] ∧
        Nonempty (BeamcProofs.Top.ResumableHop
          (LiftSsaExt.step echoRuntime (echoTarget plan.ctx.atoms.names))
          (sourceStep echoRuntime (echoFolded raw ids)) t s) := by
  obtain ⟨plan, mc, prepared, planned, finished, moduleAt, ctx, named, _, literals⟩ := echoCompiles
  obtain ⟨raw, ids, projected, _, sourceRows⟩ := echoRawProjection plan mc moduleAt ctx named
  exact ⟨plan, raw, ids, prepared, echoSequential prepared planned finished, projected,
    echoResumableHop _ raw ids sourceRows (echoBodySite plan mc literals)⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho
