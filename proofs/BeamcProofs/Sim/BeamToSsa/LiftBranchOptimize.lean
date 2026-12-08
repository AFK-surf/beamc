import BeamcProofs.Sim.BeamToSsa.LiftBranchPrepare
import BeamcProofs.Sim.BeamToSsa.LiftFixtureFacts

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program

open scoped Evaluation
open Evaluation (replicateValTypes)

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

namespace Branch

attribute [local cbv_eval] BeamcProofs.Opt.FullPassSound.Fold.clone_terminator

private def branchFacts : opt.facts.Facts :=
  ⟨vec [vec [.Any, .Any, .Any, .Any, .Any]], vec [vec [.Any]], vec [⟨vec [15#u64]⟩], ⟨vec [0#u64]⟩⟩

private theorem useCounts :
    opt.cfg.use_counts function = ok (vec [1#u32, 1#u32, 0#u32, 1#u32, 1#u32]) := by
  rcases System.Platform.numBits_eq with bits | bits <;>
    (conv_lhs => cbv) <;> with_unfolding_all rfl

-- None of these terminators is a conditional branch on a comparison
-- value, so the production loop leaves both accumulators unchanged.
private theorem canonLoop (facts : opt.facts.Facts) (uses : alloc.vec.Vec U32) :
    opt.fold.canon_cmps_loop0 0#usize facts uses function.blocks 0#u32 function.blocks.len 0#usize =
      ok (facts, function.blocks, 0#u32) := by
  rcases System.Platform.numBits_eq with bits | bits <;>
    (conv_lhs => cbv) <;> with_unfolding_all rfl

theorem canon (atoms : alloc.vec.Vec String) :
    ∃ facts next, opt.facts.Facts.all_any (core atoms) = ok facts ∧
      opt.fold.canon_cmps (core atoms) 0#usize facts = ok (0#u32, core atoms, next) := by
  refine ⟨branchFacts, branchFacts, ?_, ?_⟩
  · rcases System.Platform.numBits_eq with bits | bits <;>
      (conv_lhs => cbv) <;> with_unfolding_all rfl
  · have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) (core atoms).functions 0#usize =
        ok function := by with_unfolding_all rfl
    have write : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) (core atoms).functions 0#usize =
        ok (function, (core atoms).functions.set 0#usize) := by
      rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
        ← alloc.vec.Vec.index_slice_index, read]
      change Aeneas.Std.bind (ok function) _ = _
      rw [bind_ok]
    unfold opt.fold.canon_cmps
    rw [read, bind_ok, useCounts, bind_ok, write, bind_ok]
    change Aeneas.Std.bind (opt.fold.canon_cmps_loop0 0#usize branchFacts
      (vec [1#u32, 1#u32, 0#u32, 1#u32, 1#u32]) function.blocks 0#u32 function.blocks.len 0#usize) _ = _
    simp only [canonLoop, bind_ok]
    with_unfolding_all rfl

/-- The actual entry passes its incoming value to the block containing
SELECT_VAL. Block merging substitutes that parameter into the switch. -/
private def branchTerm (onMatch onDefault : U32) : ssa.SsaTerm :=
  .Switch 0#u32 .Exact (vec [⟨.Small 0#i64, onMatch, vec []⟩]) onDefault (vec [])

def merged : ssa.SsaFunction :=
  { function with blocks := vec [
    ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], branchTerm 3#u32 2#u32⟩,
    ⟨1#u32, vec [], vec [], .Unreachable⟩, function.blocks.val[2], function.blocks.val[3]] }

def compacted : ssa.SsaFunction :=
  { function with blocks := vec [
    ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], branchTerm 2#u32 1#u32⟩,
    { function.blocks.val[2] with id := 1#u32 }, { function.blocks.val[3] with id := 2#u32 }] }

set_option maxHeartbeats 2000000 in
theorem mergeProduction : opt.rewrite.merge_blocks function = ok (1#u32, merged) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

set_option maxHeartbeats 2000000 in
theorem compactProduction : opt.rewrite.remove_unreachable merged = ok compacted := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end Branch

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
