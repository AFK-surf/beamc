import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.Apply
import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Opt.Extracted.KernelEvalHelpers

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 1000000

namespace BeamcProofs.Opt.FullPassSound.InlineTcoExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open InlineAndTco InlineAndTco.TailCall
open scoped OptimizerFixture.Evaluation

attribute [local cbv_opaque] tcoAtomTable

def external : Exports := fun _ _ _ => .undefined

/-- The metadata epilogue refreshes the executable rows after TCO. -/
def rowFacts : opt.facts.Facts := { converted.fx with exec := folded.fx.exec }

theorem tco_run : opt.tco.tco folded.p 0#usize folded.fx = ok (1#u32, converted.p, rowFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem hoist_run : opt.bsm.hoist_starts withLoopHeader rowFacts 0#usize =
    ok (0#u32, withLoopHeader, rowFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

/-- `bsm::resume_known_starts` finds no start on a match context (there is no
`BsStartMatch`): the function is unchanged. -/
theorem resume_run : opt.bsm.resume_known_starts tcoBeforeFn = ok (0#u32, tcoBeforeFn) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem read_slot :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _)
      folded.p.functions 0#usize = ok (tcoBeforeFn, folded.p.functions.set 0#usize) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem same_slot :
    ({ atom_table := folded.p.atom_table, functions := folded.p.functions.set 0#usize tcoBeforeFn,
        exports := folded.p.exports, literals := folded.p.literals, on_load := folded.p.on_load,
        records := folded.p.records } : ssa.SsaProgram) = folded.p := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem row_run : opt.tco_one folded.p folded.fx 0#usize folded.st =
    ok (converted.p, rowFacts, converted.st) := by
  unfold opt.tco_one
  simp only [read_slot, bind_ok, BeamcProofs.Opt.Extracted.KernelEval.k_prod_cases]
  simp only [resume_run, bind_ok, BeamcProofs.Opt.Extracted.KernelEval.k_prod_cases]
  rw [same_slot, tco_run]
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem before_verified : ssa.verify.verify_code tcoBeforeFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem after_verified : ssa.verify.verify_code withLoopHeader = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem lower_before : ∃ source, CoreToFullSsa.program (funIndex := none) folded.p external = some source :=
  ⟨_, by conv_lhs => cbv⟩

theorem lower_after : ∃ target, CoreToFullSsa.program (funIndex := none) converted.p external = some target :=
  ⟨_, by conv_lhs => cbv⟩

theorem changed : folded.p ≠ converted.p := by
  intro same
  have blocks := congrArg (fun p : ssa.SsaProgram =>
    p.functions.val.head?.map (fun f => f.blocks.val.length)) same
  change some 1 = some 2 at blocks
  cases blocks

theorem lower_stable : ∃ target, CoreToFullSsa.program (funIndex := none) stable.p external = some target :=
  ⟨_, by conv_lhs => cbv⟩

theorem converted_no_primitive {source : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) converted.p external = some source)
    {m pc : Nat} {body : PrimBlock} (read : (source.blocks m)[pc]? = some (.prim body)) : False := by
  conv_lhs at lowered => cbv
  cases Option.some.inj lowered
  by_cases here : m = 25
  · subst m
    rcases pc with _ | (_ | (_ | pc)) <;> simp [List.lookup] at read
  · have outside : (m == 25) = false := by simp [here]
    simp [List.lookup, outside] at read

theorem loop_segments_fit {graph} (built : ssa.verify.build_segments withLoopHeader = ok graph) :
    graph.slist.val.length < 2 ^ 32 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs at built => cbv
    cases ok_injective built
    change 2 < 2 ^ 32
    decide

end BeamcProofs.Opt.FullPassSound.InlineTcoExample
