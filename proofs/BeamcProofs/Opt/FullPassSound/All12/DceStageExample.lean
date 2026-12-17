import BeamcProofs.Opt.FullPassSound.All12.MultiPassRewriteFixture
import BeamcProofs.Opt.Extracted.DceStage

namespace BeamcProofs.Opt.FullPassSound.Dce.ProductionExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open EmittedIsaYieldAndMultiPass (mkCoreProg afterMergeBlocksFn)
open Spec FullMachine FullSsa Extracted Gvn
open scoped OptimizerFixture.Evaluation

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 600000

private def entryRow (instructions : alloc.vec.Vec ssa.SsaInstr) : ssa.SsaBlock :=
  { id := 0#u32
    params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
    instrs := instructions
    term := .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac)) }

def beforeFn : ssa.SsaFunction :=
  { afterMergeBlocksFn with
    blocks := alloc.vec.Vec.from
      [entryRow (alloc.vec.Vec.from [.ConstSmall 1#u32 99#i64] (by scalar_tac))] (by scalar_tac) }

def afterFn : ssa.SsaFunction :=
  { beforeFn with blocks := alloc.vec.Vec.from [entryRow (alloc.vec.Vec.new _)] (by scalar_tac) }

def input : ssa.SsaProgram := mkCoreProg beforeFn
def output : ssa.SsaProgram := mkCoreProg afterFn
def external : Exports := fun _ _ _ => .undefined

/-- The actual cleanup pass deletes the unused constant and retains the return. -/
theorem removes_dead_constant : opt.rewrite.dce beforeFn = ok afterFn := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem writeback : {input with functions := input.functions.set 0#usize afterFn} = output := by
  change {input with functions := input.functions.set 0#usize afterFn} =
    {input with functions := (mkCoreProg afterFn).functions}
  congr 1

private def deadWrite : PrimBlock := ⟨.move, [.constant (.int 99)], [2], none⟩

private theorem lower_exists : ∃ source, CoreToFullSsa.program (funIndex := none) input external = some source := by
  exact ⟨_, by conv_lhs => cbv⟩

noncomputable def referenceInput : Program := lower_exists.choose

theorem lower_input : CoreToFullSsa.program (funIndex := none) input external = some referenceInput :=
  lower_exists.choose_spec

private theorem reference_blocks (m : Nat) :
    referenceInput.blocks m =
      (List.lookup m [(0, #[Block.prim deadWrite, .control (.retMany [.param 1])])]).getD #[] := by
  have compiled := lower_input
  conv_lhs at compiled => cbv
  exact (congrArg (fun p : Program => p.blocks m) (Option.some.inj compiled)).symm

theorem verified : ssa.verify.verify_code beforeFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem edges_fit {graph} (built : ssa.verify.build_segments beforeFn = ok graph) :
    graph.slist.val.length < 2 ^ 32 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs at built => cbv
    cases Result.ok_injective built
    change 0 < 2 ^ 32
    decide

private theorem ids : FunctionIds input := by
  intro i f selected
  change [beforeFn][i]? = some f at selected
  cases i with
  | zero =>
    have same : beforeFn = f := Option.some.inj selected
    subst f
    rfl
  | succ i => simp at selected

private theorem export_arity : ExportArity input referenceInput beforeFn := by
  apply export_arity_of_table lower_input ids (fi := 0#usize) rfl (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified)
  · intro m n a id named _ f atSlot
    have eq : beforeFn = f := Option.some.inj atSlot
    subst f
    rw [CoreToFullSsa.programLink_exportId] at named
    obtain ⟨⟨rowMod, rowFun, rowArity, rowId⟩, member, namedRow⟩ :=
      List.exists_of_findSome?_eq_some named
    change (rowMod, rowFun, rowArity, rowId) ∈ [(0#u32, 1#u32, 1#u32, 0#u32)] at member
    cases List.mem_singleton.mp member
    simp at namedRow
    exact namedRow.2.2.1
  · intro _ _ _ impossible
    cases impossible

private theorem all_primitive_blocks_constant {m pc : Nat} {body : PrimBlock}
    (read : (referenceInput.blocks m)[pc]? = some (.prim body)) : ConstantWrite body := by
  rw [reference_blocks] at read
  by_cases thisModule : m = 0
  · subst m
    rcases pc with _ | (_ | pc)
    · change some (Block.prim deadWrite) = some (.prim body) at read
      cases read
      exact ⟨.int 99, 2, rfl⟩
    · change some (Block.control (.retMany [.param 1])) = some (.prim body) at read
      cases read
    · change #[Block.prim deadWrite, .control (.retMany [.param 1])][pc + 2]? = some (.prim body) at read
      simp at read
  · have unequal : (m == 0) = false := by simp [thisModule]
    simp [List.lookup, unequal] at read

theorem static_input
    (run : DceExecution input {input with functions := input.functions.set 0#usize afterFn} 0#usize) :
    StaticInput run referenceInput := by
  have selected : beforeFn = run.original := Option.some.inj run.sourceAt
  refine ⟨selected ▸ (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified), ?_, ?_, ?_, fun _ _ _ _ read => all_primitive_blocks_constant read,
    ?_, ids, selected ▸ export_arity⟩
  · rw [← selected]
    change 1 < 2 ^ 32
    decide
  · rw [← selected]
    change 1 ≤ 2 ^ 32
    decide
  · rw [writeback]
    decide
  · rw [← selected]
    exact fun _ => edges_fit

/-- This production edit creates a fully certified stage from static input
checks and succeeds on an actual dead instruction. -/
theorem dead_constant_stage (contract : ProgramPassContract) :
    ∃ (exports : Exports) (target : Program),
      CoreToFullSsa.program (funIndex := none) output exports = some target ∧
      ProductionOptStage contract referenceInput target := by
  obtain ⟨run⟩ := dce_execution (input := input) (index := 0#usize)
    (original := beforeFn) rfl (by exact rfl) removes_dead_constant
  obtain ⟨target, lowered, stage⟩ := ProductionOptStage.ofDceVerified
    (contract := contract) run lower_input (by intro _ _ _ _ impossible; cases impossible) (static_input run)
  exact ⟨run.edit.pcLayout.exports external, target, writeback ▸ lowered, stage⟩

end BeamcProofs.Opt.FullPassSound.Dce.ProductionExample
