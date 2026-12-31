import BeamcProofs.Opt.Preserve.MergePreserve
import BeamcProofs.Opt.Preserve.PruneUses
import BeamcProofs.Opt.Preserve.DceFacts
import BeamcProofs.Opt.Preserve.ScheduleStep
import BeamcProofs.Opt.Extracted.CleanupStaticStage
import BeamcProofs.Opt.Extracted.ValidatedSteps
/-
  The production cleanup preserves `VerifiedFacts`.

  `opt.rewrite.cleanup` runs `remove_unreachable`, `merge_blocks`, `remove_unreachable` and `dce`
  twice (`Cleanup.Execution`). Each phase preserves the facts; `merge_blocks` additionally needs
  every block reachable, which the `remove_unreachable` right before it establishes.
  `opt.rewrite.cleanup_then_schedule` adds the scheduler (`schedule_preserves`).
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa

/-- **Every phase of a production cleanup preserves `VerifiedFacts`.** -/
theorem Cleanup.Execution.verified {f g : ssa.SsaFunction}
    (phases : Extracted.Cleanup.Execution f g) (h : VerifiedFacts f) (rows : RowsFit f.blocks.val) :
    VerifiedFacts g ∧ RowsFit g.blocks.val := by
  obtain ⟨h1, rows1⟩ := prune_preserves h rows phases.pruneFirst
  have reach1 := prune_reachable h rows phases.pruneFirst
  obtain ⟨h2, rows2⟩ := merge_preserves h1 rows1 reach1 phases.merge
  obtain ⟨h3, rows3⟩ := prune_preserves h2 rows2 phases.pruneSecond
  have h4 := dce_preserves h3 rows3 phases.sweepFirst
  have rows4 := dce_rows_of_run h3 rows3 phases.sweepFirst
  exact ⟨dce_preserves h4 rows4 phases.sweepSecond, dce_rows_of_run h4 rows4 phases.sweepSecond⟩

/-- **`opt.rewrite.cleanup` preserves `VerifiedFacts`** (and the row budget). -/
theorem cleanup_preserves {f g : ssa.SsaFunction} (h : VerifiedFacts f) (rows : RowsFit f.blocks.val)
    (run : opt.rewrite.cleanup f = ok g) : VerifiedFacts g ∧ RowsFit g.blocks.val := by
  obtain ⟨phases⟩ := Extracted.Cleanup.execution run
  exact Cleanup.Execution.verified phases h rows

/-- **`opt.rewrite.cleanup_then_schedule` preserves `VerifiedFacts`** (and the row budget). -/
theorem cleanup_then_schedule_preserves {f g : ssa.SsaFunction}
    (h : VerifiedFacts f) (rows : RowsFit f.blocks.val)
    (run : Extracted.ValidatedSteps.CleansTo f g) :
    VerifiedFacts g ∧ RowsFit g.blocks.val := by
  obtain ⟨steps⟩ := Extracted.Cleanup.scheduled_execution run
  obtain ⟨h', rows'⟩ := cleanup_preserves h rows steps.cleanup
  rcases steps.schedule with ⟨_, scheduled⟩ | same | ⟨_, scheduled, _⟩
  · exact schedule_preserves h' rows' scheduled
  · rw [same]; exact ⟨h', rows'⟩
  · exact schedule_preserves h' rows' scheduled

end BeamcProofs.Opt.Preserve
