import BeamcProofs.Opt.Extracted.OptFoldStaticStage
import BeamcProofs.Opt.FullPassSound.All12.FoldLiteralFactsExample
import BeamcProofs.Opt.FullPassSound.All12.FoldLiteralVerifyExample
import BeamcProofs.Opt.FullPassSound.All12.CheckedFactsGround

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 1000000

namespace BeamcProofs.Opt.FullPassSound.FoldLiteralExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa Extracted Fold
open scoped OptimizerFixture.Evaluation

private theorem function_at {i : Nat} {f : ssa.SsaFunction}
    (stored : input.functions.val[i]? = some f) : f = beforeFn :=
  List.mem_singleton.mp (List.mem_of_getElem? stored)

private theorem row_at {i : Nat} {block : ssa.SsaBlock}
    (stored : beforeFn.blocks.val[i]? = some block) : block = row (vector [raw, boxed]) :=
  List.mem_singleton.mp (List.mem_of_getElem? stored)

private theorem instruction_at {i j : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (atRow : beforeFn.blocks.val[i]? = some block)
    (atInstruction : block.instrs.val[j]? = some instruction) : instruction = raw ∨ instruction = boxed := by
  have member := List.mem_of_getElem? atInstruction
  rw [row_at atRow] at member
  rcases List.mem_cons.mp member with first | second
  · exact .inl first
  · exact .inr (List.mem_singleton.mp second)

private theorem source_edges :
    ∀ graph, ssa.verify.build_segments beforeFn = ok graph → graph.slist.val.length < 2 ^ 32 := by
  apply CheckedFactsGround.verifySegments_fit_of_len_eval (n := 0)
  · rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
  · decide

private theorem index_bounds : FactReadScope.IndexBounds input := by
  constructor
  · change 1 ≤ UScalar.max .U32
    rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq]
    decide
  · intro f member
    have same : f = beforeFn := List.mem_singleton.mp member
    rw [same]
    change 2 < 2 ^ 32
    decide
  · intro f member
    have same : f = beforeFn := List.mem_singleton.mp member
    rw [same]
    apply CheckedFactsGround.segmentEdgesFit_of_len_eval (n := 0)
    · rcases System.Platform.numBits_eq with bits | bits
      all_goals
        conv_lhs => cbv
    · decide

private theorem entry_shapes : FoldEntryShapes input where
  parameters := by
    intro index fn block stored head
    have sameFn := function_at stored
    subst fn
    have same : block = row (vector [raw, boxed]) := Option.some.inj head.symm
    rw [same]
    rfl
  exports := by
    intro m n arity id fn declared stored
    have same := function_at stored
    subst fn
    have exportRow : (m, n, arity, id) = (0#u32, 1#u32, 1#u32, 0#u32) :=
      List.mem_singleton.mp declared
    cases exportRow
    rfl

private theorem static_replay : UnboxScalar.StaticReplayProgram input where
  functions := by
    intro fi fn stored
    rw [function_at stored]
    refine ⟨before_verified, source_edges, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j block dst value atRow atInstruction
      rcases instruction_at atRow atInstruction with constant | box
      · cases constant
        exact .inr rfl
      · cases box
    · intro i j block dst lhs rhs op exit atRow atInstruction
      rcases instruction_at atRow atInstruction with constant | box <;> cases op <;>
        first | cases constant | cases box
    · intro i j block dst elements needsCheck atRow atInstruction
      rcases instruction_at atRow atInstruction with constant | box <;> first | cases constant | cases box
    · intro i j block dsts args intrinsic modAtom funAtom fail atRow atInstruction
      rcases instruction_at atRow atInstruction with constant | box <;> first | cases constant | cases box
    · intro i j block dsts args fail atRow atInstruction
      rcases instruction_at atRow atInstruction with constant | box <;> first | cases constant | cases box
  literalFits := by
    intro id elements stored
    have member := List.mem_of_getElem? stored
    change _ ∈ [] at member
    cases member

private theorem initial_ranges : FactsWellFormed initialFacts := by
  constructor
  · intro index id values claim atValues atClaim
    have same := List.mem_singleton.mp (List.mem_of_getElem? atValues)
    subst values
    have member := List.mem_of_getElem? atClaim
    change claim ∈ [witness.ValFact.Any, .Any, .Any] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at member
    subst claim
    trivial
  · intro index id values claim atValues atClaim
    have same := List.mem_singleton.mp (List.mem_of_getElem? atValues)
    subst values
    have same := List.mem_singleton.mp (List.mem_of_getElem? atClaim)
    subst claim
    trivial

private theorem literal_fragment : LiteralFoldInput beforeFn where
  instructions := by
    intro i j block instruction atRow atInstruction
    rcases instruction_at atRow atInstruction with rfl | rfl
    · exact .constant _ _
    · exact .box _ _ rfl
  noBranch := by
    intro i block cond yes no ys ns atRow notReturn
    rw [row_at atRow] at notReturn
    cases notReturn
  boxes := by
    intro i j block instruction dst atRow atInstruction movable
    rcases instruction_at atRow atInstruction with rfl | rfl
    · cases movable
    · cases movable
      exact ⟨1#u32, 0, 0, row (vector [raw, boxed]), 41#i64, rfl, rfl, rfl, rfl⟩
  literalsFit := by
    intro block dst value atBlock atInstruction
    have same : block = row (vector [raw, boxed]) := List.mem_singleton.mp atBlock
    rw [same] at atInstruction
    rcases List.mem_cons.mp atInstruction with constant | box
    · cases constant
      exact ⟨_, by conv_lhs => cbv⟩
    · have impossible := List.mem_singleton.mp box
      cases impossible
  orderFit := by
    intro cfg produced
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs at produced => cbv
      cases Result.ok_injective produced
      change 1 < 2 ^ 32
      decide

theorem fold_literal_stage (contract : ProgramPassContract) :
    ∃ source target, CoreToFullSsa.program (funIndex := none) input external = some source ∧
      CoreToFullSsa.program (funIndex := none) output external = some target ∧ ProductionOptStage contract source target := by
  obtain ⟨source, before⟩ := lower_before
  obtain ⟨target, after⟩ := lower_after
  exact ⟨source, target, before, after, .ofFoldLiteralInputs folds_box rfl before after
    (by intro _ _ _ _ impossible; cases impossible) declarations_check checked_facts program_verified index_bounds
    entry_shapes static_replay initial_ranges literal_fragment
    (ContractCalleesNotApply.of_arity fun _ member => by
      cases List.mem_singleton.mp member
      constructor <;> simp)⟩

/-- The Step 4 driver uses the same verified fixture and checks its one
executable row. -/
theorem literal_checks :
    Nonempty (OptFold.LiteralChecks input output 0#usize initialFacts) := by
  refine ⟨⟨beforeFn, rfl, witnesses, declarations_check, checked_facts, program_verified,
    index_bounds, entry_shapes, static_replay, initial_ranges, literal_fragment, ?_⟩⟩
  intro row inside
  have atFirst : row = 0#usize := by
    apply UScalar.eq_of_val_eq
    change row.val < 1 at inside
    change row.val = 0
    omega
  subst row
  exact ⟨_, rfl, by conv_lhs => cbv⟩

end BeamcProofs.Opt.FullPassSound.FoldLiteralExample
