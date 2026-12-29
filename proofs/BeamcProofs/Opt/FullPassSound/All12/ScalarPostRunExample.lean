import BeamcCore.Opt.Stages
import BeamcProofs.Opt.FullPassSound.All12.GvnStageExample
import BeamcProofs.Opt.FullPassSound.All12.PeepholeStageFixture
import BeamcProofs.Opt.Extracted.KernelEvalHelpers
import BeamcProofs.Opt.Extracted.ValidatedSteps

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 1000000

namespace BeamcProofs.Opt.FullPassSound.ScalarPostExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open EmittedIsaYieldAndMultiPass (mkCoreProg)
open Spec FullMachine FullSsa Extracted Gvn.ProductionExample
open Fold.PeepholeExample (facts)
open KernelEval (k_prod_cases)
open scoped OptimizerFixture.Evaluation

abbrev input : ssa.SsaProgram := mkCoreProg beforeFn
abbrev output : ssa.SsaProgram := mkCoreProg afterFn

theorem peephole_keeps_constants : opt.fold.peephole input 0#usize facts = ok (input, facts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem cleanup_core_keeps_returned_constant : opt.rewrite.cleanup afterFn = ok afterFn := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem schedule_keeps_returned_constant :
    opt.rewrite.schedule_coalesce_adjacent_arith afterFn = ok (0#u32, afterFn) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem cleanup_keeps_returned_constant {st : opt.OptStats} (off : st.opt_verify_on = false) :
    opt.rewrite.cleanup_then_schedule afterFn st = ok (afterFn, st) :=
  ValidatedSteps.cleanup_then_schedule_off off cleanup_core_keeps_returned_constant
    schedule_keeps_returned_constant

def afterFacts : opt.facts.Facts :=
  { facts with
    vals := alloc.vec.Vec.from
      [alloc.vec.Vec.from [.Any, .SmallInt 7#i64 7#i64, .Any] (by scalar_tac)] (by scalar_tac) }

theorem local_fixpoint_refines_constant :
    opt.fold.local_fixpoint output 0#usize facts = ok (true, afterFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem licm_has_no_loop : opt.licm.licm output 0#usize afterFacts = ok (0#u32, output, afterFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem sink_has_no_box : opt.sink.sink_boxes afterFn = ok (0#u32, afterFn) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem writeback : output.functions.set 0#usize afterFn = output.functions := by
  apply alloc.vec.Vec.ext
  rfl

private theorem read_output :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) output.functions 0#usize =
      ok (afterFn, output.functions.set 0#usize) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem after_verified : ssa.verify.verify_code afterFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem local_fixpoint_after_writeback :
    opt.fold.local_fixpoint { output with functions := output.functions.set 0#usize afterFn }
      0#usize facts = ok (true, afterFacts) := by
  rw [writeback]
  exact local_fixpoint_refines_constant

private theorem licm_after_writeback :
    opt.licm.licm { output with functions := output.functions.set 0#usize afterFn } 0#usize afterFacts =
      ok (0#u32, output, afterFacts) := by
  rw [writeback]
  exact licm_has_no_loop

private theorem read_after_writeback :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _)
      (output.functions.set 0#usize afterFn) 0#usize = ok (afterFn, output.functions.set 0#usize) := by
  rw [writeback]
  exact read_output

private theorem add_zero (x : U32) : x + 0#u32 = ok x := by
  obtain ⟨sum, run, value⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (U32.add_spec (x := x) (y := 0#u32) (by scalar_tac))
  have same : sum = x := by apply UScalar.eq_of_val_eq; simpa using value
  simpa only [same] using run

/-- The full extracted post-pass removes the duplicate constant and records
one GVN deletion. The remaining counters retain their values and `local_fixpoint`
records the constant fact. -/
theorem scalar_post_removes_duplicate (stats : opt.OptStats) {nextCount : U32}
    (next : stats.gvn_removed + 1#u32 = ok nextCount) (off : stats.opt_verify_on = false) :
    opt.scalar_post input facts 0#usize stats =
      ok (output, afterFacts, { stats with gvn_removed := nextCount }) := by
  simp only [opt.scalar_post, peephole_keeps_constants, removed_one, next, read_output,
    cleanup_keeps_returned_constant, off, local_fixpoint_after_writeback, licm_after_writeback,
    read_after_writeback, sink_has_no_box, bind_ok, k_prod_cases, add_zero]
  rw [writeback]

theorem default_stats_start_at_zero :
    ∃ stats, opt.OptStats.Insts.CoreDefaultDefault.default = ok stats ∧
      stats.gvn_removed + 1#u32 = ok 1#u32 ∧ stats.opt_verify_on = false := by
  let empty : opt.OptStats := {
    facts_accepted := 0#u32
    facts_rejected := 0#u32
    inlined := 0#u32
    tco_loops := 0#u32
    sroa_sites := 0#u32
    dual_abi := 0#u32
    gvn_removed := 0#u32
    licm_hoisted := 0#u32
    unboxed := 0#u32
    sroa_phis := 0#u32
    spec_loops := 0#u32
    escape := ⟨0#u32, 0#u32, 0#u32, 0#u32⟩
    flags_cleared := 0#u32
    bs_starts_hoisted := 0#u32
    spec_returns := 0#u32
    boxes_sunk := 0#u32
    fell_back := false
    opt_verify_on := false
    opt_verify_validated := 0#u32
    opt_verify_rejected := 0#u32
    opt_verify_reject_fn := 0#u32
    opt_verify_reject_pass := 0#u8
    opt_verify_reject_code := 0#u8 }
  refine ⟨empty, ?_, ?_, rfl⟩
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem changed : input ≠ output := by
  intro same
  have count := congrArg (fun p : ssa.SsaProgram =>
    (p.functions.val.head?.map fun f => f.blocks.val.head?.map fun b => b.instrs.val.length)) same
  change some (some 2) = some (some 1) at count
  cases count

end BeamcProofs.Opt.FullPassSound.ScalarPostExample
