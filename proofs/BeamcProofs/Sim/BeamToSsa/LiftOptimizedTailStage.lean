import BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailStagePaths
import BeamcProofs.Opt.FullPassSound.All12.NativeFamilyStages
import BeamcProofs.Opt.Extracted.RemoveUnreachable

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailStage

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open LiftOptimizedEcho.Fixture (vec)
open LiftOptimizedEcho.Fixture.TailCall

/-- Evaluate each extracted rewrite and connect it through the standard
production stage interface. The intermediate program has the dead row
produced by the merge, and compaction then removes that row. -/
theorem pipeline (atoms : alloc.vec.Vec String) :
    ProductionPipeline (fun _ => True) (before atoms) (compacted atoms) := by
  obtain ⟨hMerge, hCompact⟩ := boundaries atoms
  have compactEntry {call : ExportedCall} {t s : Point}
      (ht : call.entry (compacted atoms) = some t)
      (hs : call.entry (merged atoms) = some s) :
      t = s ∧ ∃ value, s = ⟨31, 0⟩ ∧ call.args = [value] := by
    have same := Option.some.inj (ht.symm.trans ((call_entry atoms call).2.trans hs))
    exact ⟨same, entry_shape atoms ((call_entry atoms call).1.symm.trans hs)⟩
  have changed : compactedCallee ≠ mergedCallee := by
    intro equal
    have lengths := congrArg (fun f : ssa.SsaFunction => f.blocks.val.length) equal
    cases lengths
  refine .cons (.ofMergeBlocksClosed merge_callee (merged_projected atoms) hMerge ?_)
    (.single (.ofRefines hCompact ?_ (.ofCoreLowering (compacted_projected atoms) ?_)))
  · intro World runtime _ _ call process t s _ ht hs
    have same := Option.some.inj (ht.symm.trans ((call_entry atoms call).1.trans hs))
    subst t
    obtain ⟨value, rfl, args⟩ := entry_shape atoms hs
    rw [args]
    exact ⟨relocation true, same_entry true process value, merge_cover atoms runtime process value⟩
  · intro World runtime _ _ call process t s _ ht hs
    obtain ⟨rfl, value, rfl, args⟩ := compactEntry ht hs
    rw [args]
    exact RemoveUnreachable.semantic_refinement runtime compact_callee (relocation false) _ _
      (same_entry false process value) (fun equal => (changed equal).elim)
      (fun _ => compact_cover atoms runtime process value)
  · intro World runtime _ _ call process t s _ ht hs
    obtain ⟨rfl, value, rfl, args⟩ := compactEntry ht hs
    rw [args]
    exact removeUnreachable_infinite runtime compact_callee (relocation false) _ _
      (same_entry false process value) (fun equal => (changed equal).elim)
      (fun _ => compact_cover atoms runtime process value)

theorem tombstone (atoms : alloc.vec.Vec String) :
    ((merged atoms).blocks 31)[5]? = some (.control (.ret (.param 0))) ∧
      ((compacted atoms).blocks 31)[5]? = none := by
  constructor <;> with_unfolding_all rfl

theorem optimized_differs (atoms : alloc.vec.Vec String) : compacted atoms ≠ before atoms := by
  intro equal
  have rows := congrArg (fun code : FullSsa.Program => (code.blocks 31).size) equal
  change 5 = 6 at rows
  cases rows

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailStage
