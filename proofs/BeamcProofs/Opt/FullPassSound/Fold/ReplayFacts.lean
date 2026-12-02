import BeamcProofs.Opt.FullPassSound.Fold.Replay
import BeamcProofs.Opt.FullPassSound.Fold.InstructionExecution
import BeamcProofs.Opt.FullPassSound.Fold.TerminatorExecution

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (blockPc SingletonResult)
open Gvn (RelatedExecution)

variable {input output : ssa.SsaProgram} {fi : Usize}
  {initial final : opt.facts.Facts} {useExec : Bool}
  {run : FoldExecution input output fi initial final useExec} {source target : Program}

/-- Concrete facts needed at source locations visited by the paired machines.
The raw and boxed evaluation proofs are discharged at the instruction and edge
rules, before constructing the whole-program replay. -/
structure FoldReplayFacts (lowered : LinkedFold run source target) (runtime : Runtime World) : Prop where
  live : ∀ (state : State World) (row : Usize) (block : ssa.SsaBlock) (column : Nat),
    ProgramReachable runtime source state →
    state.currentModule = lowered.edit.original.mod_atom.val →
    lowered.edit.original.blocks.val[row.val]? = some block →
    state.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase row.val + column →
    column ≤ block.instrs.val.length →
    useExec = false ∨ execContains final fi row true
  arithmetic : ∀ {state compared : State World} {row : Usize} {column : Nat}
    {block : ssa.SsaBlock} {old : ssa.SsaInstr} {before : Block} {body : PrimBlock},
    RelatedExecution lowered.linked runtime state compared →
    state.currentModule = lowered.edit.original.mod_atom.val →
    state.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase row.val + column →
    lowered.edit.original.blocks.val[row.val]? = some block →
    block.instrs.val[column]? = some old →
    CoreToFullSsa.instr lowered.edit.original lowered.edit.referenceBase lowered.code.original.entry.params.val
      old (CoreToFullSsa.programLink input) = some before →
    rewriteBlock (lowered.edit.pcLayout lowered.edit.original.mod_atom.val) id before = .prim body →
    ∀ changed, ClearedOverflow fi final old changed →
      ∃ args values process trace, body.args.mapM (Operand.read compared.frame.regs) = some args ∧
        body.op.eval runtime compared.currentModule compared.process args = .values values process trace
  singleton : ∀ {state compared : State World} {row : Usize} {column : Nat}
    {block : ssa.SsaBlock} {old : ssa.SsaInstr} {before : Block} {body : PrimBlock},
    RelatedExecution lowered.linked runtime state compared →
    state.currentModule = lowered.edit.original.mod_atom.val →
    state.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase row.val + column →
    lowered.edit.original.blocks.val[row.val]? = some block →
    block.instrs.val[column]? = some old →
    CoreToFullSsa.instr lowered.edit.original lowered.edit.referenceBase lowered.code.original.entry.params.val
      old (CoreToFullSsa.programLink input) = some before →
    rewriteBlock (lowered.edit.pcLayout lowered.edit.original.mod_atom.val) id before = .prim body →
    SingletonResult runtime compared lowered.edit.updated fi final lowered.code.original.entry.params.val old body
  branch : ∀ {state compared : State World} {row : Usize}
    {old : ssa.SsaBlock} {staged : ssa.SsaFunction} {values : alloc.vec.Vec witness.ValFact}
    {pruned : Option ssa.SsaTerm},
    RelatedExecution lowered.linked runtime state compared →
    state.currentModule = lowered.edit.original.mod_atom.val →
    state.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase row.val + old.instrs.val.length →
    lowered.edit.original.blocks.val[row.val]? = some old →
    ComparisonOrigins run.original staged →
    staged.val_types = run.original.val_types →
    final.vals.val[fi.val]? = some values →
    opt.fold.prune_term staged run.definitions.deref values.deref old.term = .ok pruned →
    pruned ≠ none →
    BranchFeasible staged run.definitions.deref values.deref lowered.code.original.entry.params.val
      compared.frame.regs old.term

private theorem same_mask_bit {facts : opt.facts.Facts} {fi row : Usize} {left right : Bool}
    (a : execContains facts fi row left) (b : execContains facts fi row right) : left = right := by
  obtain ⟨first, atFirst, foundFirst⟩ := a
  obtain ⟨second, atSecond, foundSecond⟩ := b
  cases Option.some.inj (atFirst.symm.trans atSecond)
  exact Result.ok_injective (foundFirst.symm.trans foundSecond)

/-- Assemble local evaluation results at the recorded source coordinates.
Every term comes from the actual active-row pruner and its linked code. -/
theorem FoldReplayFacts.rules {runtime : Runtime World} {lowered : LinkedFold run source target}
    (facts : FoldReplayFacts lowered runtime) : FoldStepRules lowered runtime := by
  refine ⟨facts.live, ?_, ?_⟩
  · intro state compared row column block old new before after related moduleAt pc rowAt oldAt rewrite
      sourceCode targetCode
    have moduleEq : lowered.edit.pcLayout state.currentModule =
        lowered.edit.pcLayout lowered.edit.original.mod_atom.val := by rw [moduleAt]
    rw [moduleEq]
    exact lowered.fold_instruction_step rewrite sourceCode targetCode
      (fun _ bodyCode => facts.arithmetic related moduleAt pc rowAt oldAt sourceCode bodyCode)
      (fun _ bodyCode => facts.singleton related moduleAt pc rowAt oldAt sourceCode bodyCode)
  · intro state compared row old new before after related moduleAt pc rowAt newAt rewritten live beforeCode afterCode
    rw [moduleAt]
    cases rewritten with
    | inactive enabled missing =>
      rcases live with inactive | present
      · rw [enabled] at inactive
        cases inactive
      · cases same_mask_bit missing present
    | active _ same atValues prune _ _ origins =>
      exact lowered.pruned_step prune (facts.branch related moduleAt pc rowAt origins same atValues prune)
        beforeCode afterCode

/-- Exercise the shared linked certificate on the real production Fold
output once its reachable local facts have been proved. -/
noncomputable def LinkedFold.programPassOfFacts (lowered : LinkedFold run source target)
    (facts : ∀ {W : Type} (runtime : Runtime W), FoldReplayFacts lowered runtime) : ProgramPass :=
  lowered.linked.programPass (fun runtime => lowered.replay_of_rules (facts runtime).rules)

theorem LinkedFold.programPassOfFacts_apply (lowered : LinkedFold run source target)
    (facts : ∀ {W : Type} (runtime : Runtime W), FoldReplayFacts lowered runtime) :
    (lowered.programPassOfFacts facts).apply source = target :=
  lowered.linked.programPass_apply (fun runtime => lowered.replay_of_rules (facts runtime).rules)

end BeamcProofs.Opt.FullPassSound.Fold
