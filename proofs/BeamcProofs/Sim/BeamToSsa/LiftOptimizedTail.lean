import BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailAlignment
import BeamcProofs.Sim.BeamToSsa.LiftTailCallReturnFixture
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailStage
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailNative
import BeamcProofs.Sim.BeamToSsa.LiftParallel
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailSites

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedTail

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open ProgramSimulation (Reachable)
open LiftGuard LiftOptimized LiftReverse
open LiftOptimizedEcho.Fixture (vec echoRawBlocks echoRawBefore echoRawReturn echoRawEntry
  echoEntrySuccessors echoReturnSuccessors)
open LiftOptimizedEcho.Fixture.TailCall
open LiftOptimizedTailStage

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftOptimizedTail (n) : LiftMixed.ProgOf (core n) := ⟨none⟩

/-- A real CALL_ONLY transfers control to the other compiled function.
The actual merge and unreachable-block cleanup precede selection of one
decoded x86 routine with a tail jump and the original return address. -/
theorem production_tail_call_returns :
    ∃ (prep : Prepared) (raw : SourceProgram) (names : LiftSourceNames.ModuleNames),
      lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)) ∧
      lift_planned prep.plan 0#usize = ok (.Ok (caller, vec [])) ∧
      lift_planned prep.plan 1#usize = ok (.Ok (callee, vec [])) ∧
      lift_finish prep.plan functions pools = ok (.Ok (core prep.plan.ctx.atoms.names)) ∧
      LiftSourceNames.projectModules link prep.plan (fun _ => []) = some (raw, names) ∧
      raw.fetch ⟨31, 3⟩ = some (.reference (.callLocal 6 [.reg 0] .tail)) ∧
      LiftSsaExt.program (funIndex := none) (core prep.plan.ctx.atoms.names) external = some (target prep.plan.ctx.atoms.names) ∧
      opt.rewrite.merge_blocks callee = ok (1#u32, mergedCallee) ∧
      opt.rewrite.remove_unreachable mergedCallee = ok compactedCallee ∧
      compacted prep.plan.ctx.atoms.names ≠ before prep.plan.ctx.atoms.names ∧
      ProductionPipeline (fun _ => True) (before prep.plan.ctx.atoms.names) (compacted prep.plan.ctx.atoms.names) ∧
      ∃ selected : EndToEnd.TraceSelection (x86LTS LiftOptimizedTailNative.bytes) LiftOptimizedTailNative.abi runtime
          (x86RedsBackend LiftOptimizedTailNative.bytes) LiftOptimizedTailNative.costs
          (SsaToMach.FullTrace.step runtime (compacted prep.plan.ctx.atoms.names) LiftOptimizedTailNative.layout),
        let native := LiftOptimizedTailNative.state 0
        selected.represents (start process value) native ∧
        EndToEnd.SelectedTrace selected.group selected.stops native [.evReturn value] ∧
        (∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel (sourceState 0)).1 = [.evReturn value]) ∧
        LiftRename.RenamedObservableRefines names (EndToEnd.SelectedTrace selected.group selected.stops native)
          (fun trace => ∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel (sourceState 0)).1 = trace) ∧
        ∀ events, NativeCuts selected native events →
          ∃ states rawEvents, InfiniteRun (sourceStep runtime raw) (sourceState 0) states rawEvents ∧
            ∀ visible, VisiblePrefix events visible ↔ ∃ original, VisiblePrefix rawEvents original ∧
              LiftRename.trace (LiftRename.forward names) original = visible := by
  obtain ⟨prep, callerRun, calleeRun, finished⟩ := compiles
  obtain ⟨raw, names, projected, _, rows⟩ := raw_projection prep
  let atomNames := prep.plan.ctx.atoms.names
  have seq := sequential prep callerRun calleeRun finished
  have projectedSSA : LiftSsaExt.program (funIndex := none) (core atomNames) external = some (target atomNames) :=
    LiftSsaExt.program_reference (before_projected atomNames)
  have stages := pipeline atomNames
  refine ⟨prep, raw, names, seq, callerRun, calleeRun, finished, projected, rows 1 (by decide), projectedSSA,
    merge_callee, compact_callee, optimized_differs atomNames, stages, ?_⟩
  obtain ⟨quiet, done⟩ := compacted_quiet_steps atomNames
  let selected := LiftOptimizedTailNative.selection runtime _ _ quiet done
  obtain ⟨initial, returns⟩ :=
    LiftOptimizedTailNative.selection_returns runtime _ _ quiet done
  have fits : prep.plan.literals.val.length < 2 ^ 32 := by rw [prep.noLiterals]; decide
  have linked : (before atomNames).RuntimeLinked runtime := by
    right
    change (atomNames.val[25]? = some "erlang" ∨ _) ∧ (atomNames.val[34]? = some "load_nif" ∨ _)
    rw [show atomNames.val = atoms from prep.atomNames]
    exact ⟨.inl rfl, .inl rfl⟩
  have compatible : LiftRename.EncodingCompatible (LiftRename.forward names) runtime id :=
    LiftRename.RuntimeCompatible.of_constant_waiting _ _ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl)
  have validCall : call.ValidFor (before atomNames) := by
    intro arg member
    obtain rfl := List.mem_singleton.mp member
    exact .int _
  have called : call.entry (before atomNames) = some ⟨31, 0⟩ := by with_unfolding_all rfl
  have after : call.entry (compacted atomNames) = some ⟨31, 0⟩ := by with_unfolding_all rfl
  obtain ⟨_, _, finite, infinite⟩ := production_optimized_native_refines_raw
    (call := call) (foldSites := fun _ => false) (process := process)
    prep.ready fits seq finished (planned_rows prep callerRun calleeRun) projectedSSA projected stages
    trivial linked validCall called after selected initial (LiftVertical.reference_representable _)
    (aligned prep raw names rows) compatible (source_covered rows names)
  exact ⟨selected, initial, returns, ⟨4, source_returns rows⟩, finite, infinite⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedTail
