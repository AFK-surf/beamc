import BeamcProofs.Opt.FullPassSound.All12.UnboxStaticIntegerExample

namespace BeamcProofs.Opt.FullPassSound.UnboxStaticExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.Extracted.UnboxScalar
open BeamcProofs.Opt.Extracted.KernelEval (k_prod_cases k_add_u32)
open scoped OptimizerFixture.Evaluation

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 1000000

theorem conversion_run :
    opt.unbox.unbox_float_conv intPhiTargetProg 0#usize updatedFacts =
      ok (0#u32, intPhiTargetProg, updatedFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem sqrt_run :
    opt.unbox.unbox_sqrt intPhiTargetProg 0#usize updatedFacts =
      ok (0#u32, intPhiTargetProg, updatedFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem truncation_run :
    opt.unbox.unbox_trunc intPhiTargetProg 0#usize updatedFacts =
      ok (0#u32, intPhiTargetProg, updatedFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem comparison_run :
    opt.unbox.unbox_float_cmp intPhiTargetProg 0#usize updatedFacts =
      ok (0#u32, intPhiTargetProg, updatedFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem float_run :
    opt.unbox.unbox_floats intPhiTargetProg 0#usize updatedFacts =
      ok (0#u32, intPhiTargetProg, updatedFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem phi_step :
    (do
      let (sf, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
          intPhiTargetProg.functions 0#usize
      let (_, sf1) ← opt.rewrite.eliminate_trivial_phis sf updatedFacts 0#usize
      let v := index_mut_back sf1
      ok (1#u32, { intPhiTargetProg with functions := v }, updatedFacts)) =
      ok (1#u32, intPhiTargetProg, updatedFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

/-- The full extracted entry rewrites a boxed integer phi to a raw parameter,
and inserts its box at the use block. -/
theorem unboxes_phi : opt.unbox.unbox intPhiProg 0#usize initialFacts =
    ok (1#u32, intPhiTargetProg, updatedFacts) := by
  simp only [opt.unbox.unbox, integer_run, conversion_run, sqrt_run, truncation_run,
    comparison_run, float_run, bind_ok, k_prod_cases, k_add_u32 1#u32 0#u32 1#u32 rfl]
  exact phi_step

end BeamcProofs.Opt.FullPassSound.UnboxStaticExample
