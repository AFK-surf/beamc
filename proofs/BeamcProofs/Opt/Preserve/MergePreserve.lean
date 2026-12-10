import BeamcProofs.Opt.Preserve.MergeFacts
import BeamcProofs.Opt.Preserve.MergeGlue
/-
  `merge_blocks` preserves `VerifiedFacts`.

  A splicing run factors through the substituted source `fs`
  (`merge_blocks_substituted_source`): first every use is rewritten in place to its resolved
  representative, then the chains of `fs` blocks are spliced into rows. The substitution keeps
  the facts because each representative is the argument the single `Jump` into an absorbed block
  passes, whose definition precedes that `Jump` and hence every use of the parameter
  (`resolved_precedes`); the splice keeps them because no use reads an absorbed parameter any
  more (`resolved_kept`) and spliced segments only merge along those `Jump`s (`splice_preserves`).
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Extracted.MergeBlocksEntry (merge_blocks_unchanged)

/-- **`merge_blocks` preserves `VerifiedFacts`** (and the row budget) on a function whose blocks
are all reachable.

The reachability premise cannot be dropped. With an unreachable `block1: Jump block2 [p2]`,
where `p2` is a parameter of `block2` and `block1` its only predecessor, the merge binds
`p2 ↦ p2`, splices `block2` into `block1` and drops the only definition of `p2`, which the
spliced code still uses. In the production cleanup, `remove_unreachable` runs right before
`merge_blocks` and establishes `AllReachable` (`prune_reachable`); any other caller must
establish it too. -/
theorem merge_preserves {f g : ssa.SsaFunction} {count : U32} (h : VerifiedFacts f)
    (rows : RowsFit f.blocks.val) (reach : AllReachable f)
    (run : opt.rewrite.merge_blocks f = ok (count, g)) : VerifiedFacts g ∧ RowsFit g.blocks.val := by
  by_cases merged : 0#u32 < count
  · obtain ⟨plan, chains, fs, resolved, _, _, resolve, _, bind, rewritten, heldS, header, frame, ids,
      armsF, armsS, incomingF, incomingS, reachS, keptI, keptT⟩ := merge_glue run merged h rows reach
    obtain ⟨hS, rowsS⟩ := subst_preserves h rows frame rewritten
      (resolved_types h.struct bind resolve)
      (fun G defs runF hcol => resolved_precedes h rows reach armsF bind incomingF resolve runF hcol)
    exact splice_preserves hS rowsS reachS heldS header ids incomingS armsS keptI keptT
  · rw [merge_blocks_unchanged run merged]
    exact ⟨h, rows⟩

end BeamcProofs.Opt.Preserve
