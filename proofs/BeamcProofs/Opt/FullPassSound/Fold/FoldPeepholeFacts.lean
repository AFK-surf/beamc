import BeamcProofs.Opt.FullPassSound.Fold.FoldTargetReads
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeSourceFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

private theorem transfer_linked_value_facts
    {f g : ssa.SsaFunction} {base relocated : Nat} {program : Program}
    {a : ReferenceFunctionCode program f base} {b : ReferenceFunctionCode program g relocated}
    {runtime : Runtime World} {fi : Usize} {rows : FactRows}
    (same : f = g) (location : base = relocated) (resolver : a.resolve = b.resolve)
    (link : a.link = b.link)
    (known : ValueFacts (ReferenceSlotValues a runtime fi) rows) :
    ValueFacts (ReferenceSlotValues b runtime fi) rows := by
  subst g relocated
  cases ReferenceFunctionCode.eq_of_link resolver link
  exact known

private theorem same_function_after_fold
    {input folded optimized : ssa.SsaProgram} {fi : Usize}
    (fold : FunctionEdit input folded fi) (next : FunctionReplacement folded optimized fi) :
    fold.updated = next.original ∧ fold.referenceBase = next.referenceBase := by
  have updatedAt : folded.functions.val[fi.val]? = some fold.updated := by
    rw [congrArg ssa.SsaProgram.functions fold.output]
    exact vector_get_set (List.getElem?_eq_some_iff.mp fold.sourceAt).1
  have same := Option.some.inj (updatedAt.symm.trans next.sourceAt)
  refine ⟨same, ?_⟩
  have earlier := congrArg (fun p : ssa.SsaProgram => p.functions.val.take fi.val) fold.output
  simp only [alloc.vec.Vec.set_val_eq, List.take_set_of_le (Nat.le_refl _)] at earlier
  have moduleAt := (congrArg ssa.SsaFunction.mod_atom same).symm.trans fold.header.modAtom
  unfold FunctionEdit.referenceBase FunctionReplacement.referenceBase
  rw [earlier, moduleAt]

/-- When Peephole follows Fold on the same function, it can read the exact
Fold table at its output coordinates. The proof uses the linked executions
and the actual original value written at each retained definition. -/
theorem PeepholeSourceFacts.of_fold_output
    {input folded optimized : ssa.SsaProgram} {fi : Usize}
    {beforeFacts foldFacts final : opt.facts.Facts} {useExec : Bool}
    {foldRun : FoldExecution input folded fi beforeFacts foldFacts useExec}
    {peepholeRun : PeepholeExecution folded optimized fi foldFacts final}
    {source middle target : Program} {coordinates : PeepholeCoordinates peepholeRun}
    {external : Exports} {runtime : Runtime World}
    (fold : LinkedFold foldRun source middle)
    (peephole : LinkedPeephole peepholeRun coordinates middle target external)
    (facts : FoldReplayFacts fold runtime)
    (table : PeepholeFactRowMatches peepholeRun.original foldFacts fi) :
    PeepholeSourceFacts peephole runtime := by
  obtain ⟨same, base⟩ := same_function_after_fold fold.edit peepholeRun.replacement
  have values : ValueFacts (ReferenceSlotValues fold.code.updated runtime fi) foldFacts.vals :=
    fold.output_value_facts facts.rules facts.rowFit facts.values
  exact ⟨transfer_linked_value_facts same base
    (fold.code.updatedResolve.trans peephole.originalResolve.symm)
    (fold.code.updatedLink.trans peephole.originalLink.symm) values, facts.wellFormedFacts, table⟩

end BeamcProofs.Opt.FullPassSound.Fold
