import BeamcProofs.Opt.FullPassSound.All12.PeepholeStageFixture
import BeamcProofs.Opt.Extracted.PeepholeStage

namespace BeamcProofs.Opt.FullPassSound.Fold.PeepholeExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

set_option Elab.async false
set_option maxHeartbeats 3000000

private def TupleInstructions (f : ssa.SsaFunction) : Prop :=
  ∀ {i j : Nat} {block : ssa.SsaBlock} {opcode : ssa.SsaInstr},
    f.blocks.val[i]? = some block → block.instrs.val[j]? = some opcode →
    opcode = makeTuple ∨ opcode = tupleGet

private theorem fixture_instruction {instructions : alloc.vec.Vec ssa.SsaInstr} {returned : U32}
    {i j : Nat} {block : ssa.SsaBlock} {opcode : ssa.SsaInstr}
    (listed : [row instructions returned][i]? = some block)
    (stored : block.instrs.val[j]? = some opcode) : opcode ∈ instructions.val := by
  have eq := List.mem_singleton.mp (List.mem_of_getElem? listed)
  rw [eq] at stored
  exact List.mem_of_getElem? stored

private theorem source_instructions : TupleInstructions beforeFn := by
  intro _ _ _ _ listed stored
  have opcode := fixture_instruction (instructions := vector [makeTuple, tupleGet])
    (returned := 2#u32) listed stored
  change _ ∈ [makeTuple, tupleGet] at opcode
  simpa using opcode

private theorem target_instructions : TupleInstructions afterFn := by
  intro _ _ _ _ listed stored
  have opcode := fixture_instruction (instructions := vector [makeTuple])
    (returned := 0#u32) listed stored
  change _ ∈ [makeTuple] at opcode
  exact .inl (List.mem_singleton.mp opcode)

private theorem TupleInstructions.float_wf {f : ssa.SsaFunction} (layout : TupleInstructions f) :
    PeepholeFloatFunctionWf f := by
  intro _ _ _ _ listed stored
  rcases layout listed stored with rfl | rfl <;> trivial

private theorem TupleInstructions.alias_wf {f : ssa.SsaFunction} (layout : TupleInstructions f)
    (types : f.val_types.val = [.Term, .Term, .Term]) : PeepholeAliasFunctionWf f := by
  intro _ _ _ opcode listed stored
  rcases layout listed stored with eq | eq
  · rw [eq]
    change ∀ v ∈ [0#u32], f.val_types.val[v.val]? = some .Term
    intro v member
    rw [List.mem_singleton.mp member, types]
    rfl
  · rw [eq]
    change f.val_types.val[(2#u32).val]? = some .Term
    rw [types]
    rfl

private theorem TupleInstructions.integer_literals {f : ssa.SsaFunction} (layout : TupleInstructions f) :
    IntegerLiteralWf f := by
  constructor
  · intro _ _ _ _ _ _ listed stored
    rcases layout listed stored with impossible | impossible <;> cases impossible
  · intro _ _ _ _ _ listed stored
    rcases layout listed stored with impossible | impossible <;> cases impossible

private theorem only_any_facts {i j : Nat} {values : alloc.vec.Vec witness.ValFact} {fact : witness.ValFact}
    (listed : facts.vals.val[i]? = some values) (stored : values.val[j]? = some fact) : fact = .Any := by
  have eq : values = factRow := List.mem_singleton.mp (List.mem_of_getElem? listed)
  rw [eq] at stored
  have member : fact ∈ [witness.ValFact.Any, .Any, .Any] := List.mem_of_getElem? stored
  simpa using member

private theorem checked_input (run : PeepholeExecution input output 0#usize facts facts) :
    PeepholeStaticInput run := by
  have original : beforeFn = run.original := Option.some.inj run.originalAt
  have targetAt : output.functions.val[(0#usize).val]? = some run.updated := by
    rw [congrArg ssa.SsaProgram.functions run.outputIs, alloc.vec.Vec.set_val_eq,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp run.originalAt).1]
  have updated : afterFn = run.updated := Option.some.inj targetAt
  have types := congrArg ssa.SsaFunction.val_types (production_substitution_frame run.applied).2.1
  refine {
    verified := original ▸ verify_before
    codeFit := ?_
    edgesFit := original ▸ (fun _ => source_edges_fit)
    targetVerified := updated ▸ verify_after
    targetCodeFit := ?_
    targetEdgesFit := updated ▸ (fun _ => target_edges_fit)
    tableFit := ?_
    rowsFit := ?_
    sourceAliasWf := original ▸ source_instructions.alias_wf rfl
    targetAliasWf := updated ▸ target_instructions.alias_wf rfl
    sourceFloatTypes := original ▸ source_instructions.float_wf
    targetFloatTypes := updated ▸ target_instructions.float_wf
    integerLiteral := original ▸ source_instructions.integer_literals
    ranges := ?_
    table := original ▸ ⟨factRow, rfl, rfl⟩
    values := fun listed stored => only_any_facts listed stored ▸ .any }
  · rw [← original]
    change 2 < 2 ^ 32
    decide
  · rw [← updated]
    change 1 < 2 ^ 32
    decide
  · rw [← types, ← updated]
    change 3 ≤ 2 ^ 32
    decide
  · rw [← original]
    change 1 < 2 ^ 32
    decide
  · intro _ _ _ _ listed stored
    rw [only_any_facts listed stored]
    trivial

/-- The actual nonidentity result has a certified stage under the checked
tables and instruction shapes. -/
theorem tuple_projection_stage (contract : ProgramPassContract) :
    ∃ source target,
      CoreToFullSsa.program (funIndex := none) input external = some source ∧
      CoreToFullSsa.program (funIndex := none) output external = some target ∧
      ProductionOptStage contract source target := by
  obtain ⟨run⟩ := peephole_execution removes_tuple_projection
  obtain ⟨coordinates⟩ := run.coordinates
  obtain ⟨source, before⟩ := lower_before
  obtain ⟨target, after⟩ := lower_after
  have noExternal : coordinates.layout.exports external = external := by
    funext m n a
    rfl
  have noClosures : Dce.checkClosureDeclarations input output = true := by decide
  exact ⟨source, target, before, after, .ofPeepholeVerified run coordinates before
    (noExternal.symm ▸ after) (by intro _ _ _ _ impossible; cases impossible) noClosures (checked_input run)⟩

end BeamcProofs.Opt.FullPassSound.Fold.PeepholeExample
