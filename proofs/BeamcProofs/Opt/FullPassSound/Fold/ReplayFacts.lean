import BeamcProofs.Opt.FullPassSound.Fold.Replay
import BeamcProofs.Opt.FullPassSound.Fold.InstructionExecution
import BeamcProofs.Opt.FullPassSound.Fold.TerminatorExecution
import BeamcProofs.Opt.FullPassSound.Fold.ReachableBranch
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (blockPc operand SingletonResult)
open Gvn (RelatedExecution ReachableReferenceRun instructionCount)

variable {input output : ssa.SsaProgram} {fi : Usize}
  {initial final : opt.facts.Facts} {useExec : Bool}
  {run : FoldExecution input output fi initial final useExec} {source target : Program}

/-- Production Fold may prune a Branch only when its reachable condition
reads a raw Bool. The reference machine rejects a boxed float even if it
sits in a slot marked Bool. The generic Prim case in opt/wf.rs:320 allows
FloatBox to write such a slot. Retained branches use their original step. -/
def PrunedConditionsAreRaw (lowered : LinkedFold run source target) (runtime : Runtime World) : Prop :=
  ∀ {state : State World} {initialProcess : Process World} {args : List FullVal}
    {row : Usize} {old : ssa.SsaBlock} {staged : ssa.SsaFunction} {values : alloc.vec.Vec witness.ValFact}
    {replacement : ssa.SsaTerm} {cond yes no : U32} {ys ns : alloc.vec.Vec ssa.ValId},
    ProgramReachable runtime source state →
    ReachableReferenceRun lowered.code.original.cfg runtime source initialProcess args state.stack state →
    lowered.edit.original.blocks.val[row.val]? = some old →
    state.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase row.val + old.instrs.val.length →
    final.vals.val[fi.val]? = some values →
    opt.fold.prune_term staged run.definitions.deref values.deref old.term = .ok (some replacement) →
    old.term = .Branch cond yes ys no ns →
    ∃ value : Bool, (operand lowered.code.original.entry.params.val cond).read state.frame.regs =
      some (.bool value)

/-- Concrete facts needed at source locations visited by the paired machines.
The raw and boxed evaluation proofs are discharged at the instruction and edge
rules, before constructing the whole-program replay. -/
structure FoldReplayFacts (lowered : LinkedFold run source target) (runtime : Runtime World) : Prop where
  live : FoldLiveRows lowered runtime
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
  verified : ssa.verify.verify_code lowered.edit.original = .ok 0#u8
  rowFit : lowered.edit.original.blocks.val.length ≤ 2 ^ 32
  codeFit : instructionCount lowered.edit.original.blocks.val < 2 ^ 32
  edgesFit : ∀ g, ssa.verify.build_segments lowered.edit.original = .ok g →
    g.slist.val.length < 2 ^ 32
  values : ValueFacts (ReferenceSlotValues lowered.code.original runtime fi) final.vals
  rawConditions : PrunedConditionsAreRaw lowered runtime

private theorem FoldReplayFacts.branch {runtime : Runtime World} {lowered : LinkedFold run source target}
    (facts : FoldReplayFacts lowered runtime)
    {state compared : State World} {initialProcess : Process World} {args : List FullVal} {row : Usize}
    {old : ssa.SsaBlock} {staged : ssa.SsaFunction} {values : alloc.vec.Vec witness.ValFact}
    {replacement : ssa.SsaTerm}
    (related : RelatedExecution lowered.linked runtime state compared)
    (walk : ReachableReferenceRun lowered.code.original.cfg runtime source initialProcess args state.stack state)
    (pc : state.frame.point.pc = blockPc lowered.edit.original lowered.edit.referenceBase row.val + old.instrs.val.length)
    (rowAt : lowered.edit.original.blocks.val[row.val]? = some old)
    (origins : ComparisonOrigins run.original staged)
    (stored : final.vals.val[fi.val]? = some values)
    (prune : opt.fold.prune_term staged run.definitions.deref values.deref old.term = .ok (some replacement)) :
    BranchFeasible staged run.definitions.deref values.deref lowered.code.original.entry.params.val
      compared.frame.regs old.term := by
  obtain ⟨reachable, activation, masks, saved, agreement⟩ := related
  have definitions := run.defSites
  rw [← lowered.original] at definitions origins
  have known : BranchFeasible staged run.definitions.deref values.deref lowered.code.original.entry.params.val
      state.frame.regs old.term :=
    reference_branch_facts lowered.code.original facts.verified facts.rowFit facts.codeFit facts.edgesFit definitions origins rowAt pc walk.run
    (fun shape => facts.rawConditions reachable walk rowAt pc stored prune shape)
    (fun scope read gets => reference_slot_fact (initial := initialProcess) (args := args)
      facts.values stored reachable walk scope read gets)
  have keep : activation.mask = fun _ => false := by
    change lowered.linked.maskAt activation.start = _
    rw [lowered.keepsAllSlots]
  intro cond yes no ys ns shape
  obtain ⟨value, read, feasible⟩ := known shape
  have same := agreement.frame.registers.read (operand := operand lowered.code.original.entry.params.val cond)
    (fun _ _ => by rw [keep])
  exact ⟨value, same.symm.trans read, feasible⟩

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
  · intro state compared initialProcess args row old new before after related walk
      moduleAt pc rowAt newAt rewritten live beforeCode afterCode
    rw [moduleAt]
    cases rewritten with
    | inactive enabled missing =>
      rcases live with inactive | present
      · rw [enabled] at inactive
        cases inactive
      · cases same_mask_bit missing present
    | @active staged values instructions pruned _ same atValues prune _ _ origins =>
      refine lowered.pruned_step prune ?_ beforeCode afterCode
      intro changed
      cases pruned with
      | none => exact False.elim (changed rfl)
      | some replacement => exact facts.branch related walk pc rowAt origins atValues prune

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
