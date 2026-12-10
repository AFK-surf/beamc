import BeamcProofs.Opt.Preserve.MergePreserve
import BeamcProofs.Opt.Preserve.PruneUses
import BeamcProofs.Opt.Preserve.DceFacts
import BeamcProofs.Opt.Preserve.ScheduleStep
import BeamcProofs.Opt.Extracted.CleanupStaticStage
/-
  The production cleanup preserves `VerifiedFacts`.

  `opt.rewrite.cleanup` runs `remove_unreachable`, `merge_blocks`, `remove_unreachable`, `dce`
  twice and `schedule_coalesce_adjacent_arith` (`Cleanup.Execution`). Each phase preserves the
  facts; `merge_blocks` additionally needs every block reachable, which the `remove_unreachable`
  right before it establishes.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa

/-- `dce` keeps the row budget. -/
theorem dce_rows_of_run {f g : ssa.SsaFunction} (h : VerifiedFacts f) (rows : RowsFit f.blocks.val)
    (run : opt.rewrite.dce f = ok g) : RowsFit g.blocks.val := by
  obtain ⟨h0, _⟩ := h.struct.1
  obtain ⟨sel⟩ := FullPassSound.Dce.production_selection (List.getElem?_eq_getElem h0) run
  exact dce_rows sel (le_of_lt h.blocks) rows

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
  have h5 := dce_preserves h4 rows4 phases.sweepSecond
  have rows5 := dce_rows_of_run h4 rows4 phases.sweepSecond
  exact schedule_preserves h5 rows5 phases.schedule

/-- **`opt.rewrite.cleanup` preserves `VerifiedFacts`** (and the row budget). -/
theorem cleanup_preserves {f g : ssa.SsaFunction} (h : VerifiedFacts f) (rows : RowsFit f.blocks.val)
    (run : opt.rewrite.cleanup f = ok g) : VerifiedFacts g ∧ RowsFit g.blocks.val := by
  obtain ⟨phases⟩ := Extracted.Cleanup.execution run
  exact Cleanup.Execution.verified phases h rows

end BeamcProofs.Opt.Preserve
