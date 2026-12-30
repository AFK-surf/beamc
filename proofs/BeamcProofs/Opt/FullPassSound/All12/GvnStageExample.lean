import BeamcProofs.Opt.FullPassSound.All12.MultiPassRewriteFixture
import BeamcProofs.Opt.Extracted.GvnStage

namespace BeamcProofs.Opt.FullPassSound.Gvn.ProductionExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open EmittedIsaYieldAndMultiPass (mkCoreProg)
open Spec FullMachine FullSsa Extracted
open scoped OptimizerFixture.Evaluation

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 600000

private def row (instructions : alloc.vec.Vec ssa.SsaInstr) (result : ssa.ValId) : ssa.SsaBlock :=
  { id := 0#u32
    params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
    instrs := instructions
    term := .Return (alloc.vec.Vec.from [result] (by scalar_tac)) }

def beforeFn : ssa.SsaFunction :=
  { id := 0#u32
    mod_atom := 0#u32
    fun_atom := 1#u32
    arity := 1#u16
    conv := .Boxed
    param_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    blocks := alloc.vec.Vec.from
      [row (alloc.vec.Vec.from [.ConstSmall 1#u32 7#i64, .ConstSmall 2#u32 7#i64] (by scalar_tac)) 2#u32]
      (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term, .Term] (by scalar_tac) }

def afterFn : ssa.SsaFunction :=
  let instructions := alloc.vec.Vec.from [ssa.SsaInstr.ConstSmall 1#u32 7#i64] (by scalar_tac)
  { beforeFn with blocks := alloc.vec.Vec.from [row instructions 1#u32] (by scalar_tac) }

private theorem removed_one32 (bits : System.Platform.numBits = 32) :
    opt.gvn.gvn (mkCoreProg beforeFn) 0#usize = ok (1#u32, mkCoreProg afterFn) := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem removed_one64 (bits : System.Platform.numBits = 64) :
    opt.gvn.gvn (mkCoreProg beforeFn) 0#usize = ok (1#u32, mkCoreProg afterFn) := by
  conv_lhs => cbv
  with_unfolding_all rfl

/-- The extracted pass removes the second constant and rewrites its return use. -/
theorem removed_one :
    opt.gvn.gvn (mkCoreProg beforeFn) 0#usize = ok (1#u32, mkCoreProg afterFn) :=
  System.Platform.numBits_eq.elim removed_one32 removed_one64

private theorem verify_before : ssa.verify.verify_code beforeFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem gvn_edges {graph : opt.cfg.SegCfg}
    (built : opt.cfg.build_seg beforeFn = ok graph) : SegmentEdgesFit beforeFn graph := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs at built => cbv
    cases Result.ok_injective built
    intro capacity dedup starts edges capacityAt dedupAt filled
    conv_lhs at capacityAt => cbv
    cases Result.ok_injective capacityAt
    conv_lhs at dedupAt => cbv
    cases Result.ok_injective dedupAt
    conv_lhs at filled => cbv
    cases Result.ok_injective filled
    decide

private theorem verifier_edges {graph}
    (built : ssa.verify.build_segments beforeFn = ok graph) : graph.slist.val.length < 2 ^ 32 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs at built => cbv
    cases Result.ok_injective built
    change 0 < 2 ^ 32
    decide

def external : Exports := fun _ _ _ => .undefined

theorem lower_before :
    ∃ source, CoreToFullSsa.program (funIndex := none) (mkCoreProg beforeFn) external = some source := by
  exact ⟨_, by conv_lhs => cbv⟩

theorem lower_after :
    ∃ target, CoreToFullSsa.program (funIndex := none) (mkCoreProg afterFn) external = some target := by
  exact ⟨_, by conv_lhs => cbv⟩

private theorem selected_function {f : ssa.SsaFunction}
    (selected : (mkCoreProg beforeFn).functions.val[(0#usize).val]? = some f) : f = beforeFn :=
  (Option.some.inj (show some beforeFn = some f from selected)).symm

theorem verifiedInput : VerifiedInput (mkCoreProg beforeFn) 0#usize := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro f read
    have eq := selected_function read
    subst f
  · exact verify_before
  · change 2 < 2 ^ 32
    decide
  · exact fun _ => gvn_edges
  · exact fun _ => verifier_edges

/-- The nonidentity extracted edit satisfies the verified-stage premises,
including both actual edge buffers, and lowers at both endpoints. -/
theorem duplicate_constant_stage (contract : ProgramPassContract) :
    ∃ source target,
      CoreToFullSsa.program (funIndex := none) (mkCoreProg beforeFn) external = some source ∧
      CoreToFullSsa.program (funIndex := none) (mkCoreProg afterFn) external = some target ∧
      ProductionOptStage contract source target := by
  obtain ⟨source, before⟩ := lower_before
  obtain ⟨target, after⟩ := lower_after
  exact ⟨source, target, before, after,
    .ofGvnVerified removed_one verifiedInput before after (by intro _ _ _ _ equal; cases equal)⟩

end BeamcProofs.Opt.FullPassSound.Gvn.ProductionExample
