import BeamcCore.Opt.Stages
import BeamcProofs.Opt.FullPassSound.All12.OptFoldCleanupRunExample

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 1000000

namespace BeamcProofs.Opt.FullPassSound.OptFoldExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullSsa FoldLiteralExample
open BeamcProofs.Opt.Extracted.KernelEval (k_prod_cases)
open scoped OptimizerFixture.Evaluation

def initial (stats : opt.OptStats) : opt.OptRun where
  p := input
  fx := initialFacts
  st := stats
  origin := vector []
  input_bad := ⟨vector [0#u64]⟩
  keys := vector []
  specs := vector []
  no_spec := ⟨vector []⟩
  fell_back := false
  empty := false

def finished (stats : opt.OptStats) : opt.OptRun :=
  { initial stats with p := cleaned, fx := finalFacts, origin := vector [0#u32] }

theorem fold_run :
    opt.fold.fold_function input 0#usize initialFacts true = ok (output, finalFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem read_folded :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _)
      output.functions 0#usize = ok (afterFn, output.functions.set 0#usize) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem fold_one_run {st : opt.OptStats} (off : st.opt_verify_on = false) :
    opt.fold_one input initialFacts 0#usize st = ok (cleaned, finalFacts, st) := by
  simp only [opt.fold_one, fold_run, read_folded, cleanup_removes_raw off, bind_ok, k_prod_cases]
  rfl

private theorem next_slot : (0#usize : Usize) + 1#usize = ok 1#usize := by
  obtain ⟨index, added, value⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have same : index = 1#usize := UScalar.eq_of_val_eq (by simpa using value)
  exact same ▸ added

private theorem first_row (stats : opt.OptStats) (off : stats.opt_verify_on = false) :
    opt.opt_fold_loop.body (initial stats) 0#usize =
      ok (ControlFlow.cont ({ initial stats with p := cleaned, fx := finalFacts }, 1#usize)) := by
  have inside : (0#usize : Usize) < (initial stats).p.functions.len := by
    change (0#usize).val < 1
    decide
  have run : opt.fold_one (initial stats).p (initial stats).fx 0#usize (initial stats).st =
      ok (cleaned, finalFacts, (initial stats).st) := fold_one_run off
  simp only [opt.opt_fold_loop.body, ite_eq_left inside, run, bind_ok, k_prod_cases, next_slot]

/-- Initial SCCP and cleanup execute inside the actual production Fold driver. -/
theorem opt_fold_run (stats : opt.OptStats) (off : stats.opt_verify_on = false) :
    opt.opt_fold (initial stats) = ok (finished stats) := by
  have doRun : opt.skip (initial stats) = ok false := rfl
  simp only [opt.opt_fold, doRun, bind_ok, Bool.false_eq_true, ite_false]
  unfold opt.opt_fold_loop
  rw [loop.eq_1]
  simp only [first_row stats off, bind_ok]
  rw [loop.eq_1]
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem changed : input ≠ cleaned := by
  intro same
  have count := congrArg (fun p : ssa.SsaProgram =>
    p.functions.val.head?.map fun f => f.blocks.val.head?.map fun b => b.instrs.val.length) same
  change some (some 2) = some (some 1) at count
  cases count

end BeamcProofs.Opt.FullPassSound.OptFoldExample
