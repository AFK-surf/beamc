import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailCompile
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailNative
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailOptimizedPath
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailAlignment
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailSites
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailStages
import BeamcProofs.Sim.BeamToSsa.LiftPreparedLabels
import BeamcProofs.Sim.BeamToSsa.LiftContinuationTransfer


namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open ProgramSimulation (Reachable)
open LiftGuard LiftMixed LiftOptimized LiftReverse LiftReachableFrames
open LiftOptimizedEcho.Fixture (vec echoRawBefore echoRawEntry echoEntrySuccessors)
open LiftOptimizedEcho.Fixture.NonTailSum
open LiftOptimizedNonTailNative (value argument result)
open LiftOptimizedNonTailStages (external before before_projected compacted optimized_differs pathState)
open LiftOptimizedEcho.Fixture.TailCall (mergedCallee compactedCallee merge_callee compact_callee)

/-- The caller combines its saved 42 with the callee's returned 27. The
verified merge and compaction of the callee retain the non-tail return,
and the decoded native path returns the same sum. -/
theorem production_call_combines_results :
    ∃ (prep : Prepared) (raw : SourceProgram) (names : LiftSourceNames.ModuleNames),
      lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)) ∧
      lift_planned prep.plan 0#usize = ok (.Ok (caller, vec [])) ∧
      lift_planned prep.plan 1#usize = ok (.Ok (callee, vec [])) ∧
      lift_finish prep.plan functions pools = ok (.Ok (core prep.plan.ctx.atoms.names)) ∧
      LiftSourceNames.projectModules link prep.plan (fun _ => []) = some (raw, names) ∧
      raw.fetch ⟨31, 6⟩ = some (.reference (.callLocal 12 [.reg 0] (.keep 0))) ∧
      raw.fetch ⟨31, 7⟩ = some (.reference (.exec .add [.reg 1024, .reg 0] [0])) ∧
      (sourceState 7).frame.regs 0 = some argument ∧
      (sourceState 7).frame.regs 1024 = some value ∧
      LiftSsaExt.program (core prep.plan.ctx.atoms.names) external = some (target prep.plan.ctx.atoms.names) ∧
      opt.rewrite.merge_blocks callee = ok (1#u32, mergedCallee) ∧
      opt.rewrite.remove_unreachable mergedCallee = ok compactedCallee ∧
      compacted prep.plan.ctx.atoms.names ≠ before prep.plan.ctx.atoms.names ∧
      ProductionPipeline (fun _ => True) (before prep.plan.ctx.atoms.names) (compacted prep.plan.ctx.atoms.names) ∧
      ∃ selected : EndToEnd.TraceSelection (x86LTS LiftOptimizedNonTailNative.bytes)
          LiftOptimizedNonTailNative.abi runtime (x86RedsBackend LiftOptimizedNonTailNative.bytes)
          LiftOptimizedNonTailNative.costs
          (SsaToMach.FullTrace.step runtime (compacted prep.plan.ctx.atoms.names) LiftOptimizedTailNative.layout),
        let native := LiftOptimizedNonTailNative.state 0
        selected.represents (ssaState 0) native ∧
        EndToEnd.SelectedTrace selected.group selected.stops native [.evReturn result] ∧
        (∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel (sourceState 0)).1 = [.evReturn result]) ∧
        LiftRename.RenamedObservableRefines names (EndToEnd.SelectedTrace selected.group selected.stops native)
          (fun trace => ∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel (sourceState 0)).1 = trace) ∧
        ∀ events, NativeCuts selected native events →
          ∃ states rawEvents, InfiniteRun (sourceStep runtime raw) (sourceState 0) states rawEvents ∧
            ∀ visible, VisiblePrefix events visible ↔ ∃ original, VisiblePrefix rawEvents original ∧
              LiftRename.trace (LiftRename.forward names) original = visible := by
  obtain ⟨prep, callerRun, calleeRun, finished⟩ := compiles
  obtain ⟨raw, names, projected, _, rows⟩ := raw_projection prep
  let atoms := prep.plan.ctx.atoms.names
  have seq := sequential prep callerRun calleeRun finished
  have projectedSSA : LiftSsaExt.program (core atoms) external = some (target atoms) :=
    LiftSsaExt.program_reference (before_projected atoms)
  have stages := LiftOptimizedNonTailStages.pipeline atoms
  refine ⟨prep, raw, names, seq, callerRun, calleeRun, finished, projected, rows 4 (by decide), rows 7 (by decide),
    rfl, rfl, projectedSSA, merge_callee, compact_callee, optimized_differs atoms, stages, ?_⟩
  have done := (LiftOptimizedNonTailStages.compacted_steps atoms runtime process 42).2
  let selected := LiftOptimizedNonTailNative.selection runtime _ _ (optimized_steps prep seq rows) done
  obtain ⟨initial, returns⟩ := LiftOptimizedNonTailNative.selection_returns runtime _ _
    (optimized_steps prep seq rows) done
  have fits : prep.plan.literals.val.length < 2 ^ 32 := by rw [prep.noLiterals]; decide
  have compatible : LiftRename.EncodingCompatible (LiftRename.forward names) runtime id :=
    LiftRename.RuntimeCompatible.of_constant_waiting _ _ (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
  have validCall : exported.ValidFor (before atoms) := by
    intro arg member
    obtain rfl := List.mem_singleton.mp member
    exact .int _
  have called := exported_entry atoms
  obtain ⟨mergedEntry, compactedEntry⟩ := LiftOptimizedNonTailStages.call_entry atoms exported
  have after := compactedEntry.trans (mergedEntry.trans called)
  obtain ⟨_, _, finite, infinite⟩ := production_optimized_native_refines_raw
    (call := exported) (foldSites := fun _ => false) (process := process)
    prep.ready fits seq finished (planned_rows prep callerRun calleeRun) projectedSSA projected stages
    trivial (target_runtime_linked prep) validCall called after selected initial (LiftVertical.reference_representable _)
    (aligned prep seq raw names rows) compatible (source_covered rows names)
  exact ⟨selected, initial, returns, ⟨10, source_returns rows⟩, finite, infinite⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail
