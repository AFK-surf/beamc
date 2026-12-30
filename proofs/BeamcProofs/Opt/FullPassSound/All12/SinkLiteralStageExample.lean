import BeamcProofs.Opt.FullPassSound.All12.MultiPassRewriteFixture
import BeamcProofs.Opt.Extracted.SinkLiteralInputs

namespace BeamcProofs.Opt.FullPassSound.SinkLiteralExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn SinkLayout
open EmittedIsaYieldAndMultiPass (mkCoreProg afterMergeBlocksFn)
open scoped OptimizerFixture.Evaluation

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 600000

private def vector (xs : List α) (fits : xs.length ≤ Usize.max := by scalar_tac) :
    alloc.vec.Vec α := alloc.vec.Vec.from xs fits

private def literal : ssa.SsaInstr := .ConstSmall 1#u32 41#i64
private def box : ssa.SsaInstr := .BoxI64 2#u32 1#u32

private def entry (code : alloc.vec.Vec ssa.SsaInstr) : ssa.SsaBlock :=
  ⟨0#u32, vector [0#u32], code, .Jump 1#u32 (vector [])⟩

private def returning (code : alloc.vec.Vec ssa.SsaInstr) : ssa.SsaBlock :=
  ⟨1#u32, vector [], code, .Return (vector [2#u32])⟩

def beforeFn : ssa.SsaFunction :=
  { afterMergeBlocksFn with
    blocks := vector [entry (vector [literal, box]), returning (vector [])]
    val_types := vector [.Term, .I64, .Term] }

def afterFn : ssa.SsaFunction :=
  { beforeFn with blocks := vector [entry (vector [literal]), returning (vector [box])] }

private def input := mkCoreProg beforeFn
private def output := mkCoreProg afterFn
private def external : Exports := fun _ _ _ => .undefined

/-- Actual extraction moves the box from the entry to its sole-use block. -/
theorem sinks_box : opt.sink.sink_boxes beforeFn = ok (1#u32, afterFn) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem before_verified : ssa.verify.verify_code beforeFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem after_verified : ssa.verify.verify_code afterFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem lower_before : ∃ source, CoreToFullSsa.program (funIndex := none) input external = some source :=
  ⟨_, by conv_lhs => cbv⟩

private theorem lower_after : ∃ target, CoreToFullSsa.program (funIndex := none) output external = some target :=
  ⟨_, by conv_lhs => cbv⟩

private theorem fits_edges {graph} (produced : ssa.verify.build_segments beforeFn = ok graph) :
    graph.slist.val.length < 2 ^ 32 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs at produced => cbv
    cases Result.ok_injective produced
    change 1 < 2 ^ 32
    decide

private theorem checked_inputs : LiteralBoxInputs beforeFn := by
  intro row column block instruction dst atRow atInstruction movable
  have belongs : block ∈ [entry (vector [literal, box]), returning (vector [])] :=
    List.mem_of_getElem? atRow
  rcases List.mem_cons.mp belongs with atEntry | atReturn
  · rw [atEntry] at atInstruction
    have code : instruction ∈ [literal, box] := List.mem_of_getElem? atInstruction
    rcases List.mem_cons.mp code with isLiteral | isBox
    · rw [isLiteral] at movable
      cases movable
    · have isBox := List.mem_singleton.mp isBox
      rw [isBox] at movable ⊢
      cases movable
      exact ⟨1#u32, 0, 0, entry (vector [literal, box]), 41#i64, rfl, rfl, rfl, rfl⟩
  · have atReturn := List.mem_singleton.mp atReturn
    rw [atReturn] at atInstruction
    have impossible : instruction ∈ ([] : List ssa.SsaInstr) := List.mem_of_getElem? atInstruction
    cases impossible

theorem literal_box_stage (contract : ProgramPassContract) :
    ∃ source target,
      CoreToFullSsa.program (funIndex := none) input external = some source ∧
      CoreToFullSsa.program (funIndex := none) output external = some target ∧
      ProductionOptStage contract source target := by
  obtain ⟨source, sourceCode⟩ := lower_before
  obtain ⟨target, targetCode⟩ := lower_after
  refine ⟨source, target, sourceCode, targetCode, .ofSinkLiteralInputs sinks_box (fi := 0#usize)
    rfl rfl sourceCode targetCode ?_ (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify before_verified) ?_ (fun _ => fits_edges) checked_inputs⟩
  · intro _ _ _ _ impossible
    cases impossible
  · change 2 < 2 ^ 32
    decide

end BeamcProofs.Opt.FullPassSound.SinkLiteralExample
