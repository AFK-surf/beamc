import BeamcProofs.Opt.FullPassSound.Fold.ReturnFacts
import BeamcProofs.Opt.FactsCheckSound

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt Spec
open FactsProofs (gamma leq_eq leq_sound)
open FactsCheckProofs (getP retsOf ParamsOK TermOK)

/-- The parameter check transports a fact for the caller's actual argument
to the corresponding entry slot in the callee. -/
theorem checked_parameter_value {core : ssa.SsaProgram} {facts : opt.facts.Facts}
    {fi : Nat} {callee : ssa.SsaFunction} {entry : ssa.SsaBlock}
    {args : List ssa.ValId} {callerFacts : List witness.ValFact}
    (checked : ParamsOK core fi args callerFacts facts)
    (calleeAt : core.functions.val[fi]? = some callee) (entryAt : callee.blocks.val[0]? = some entry)
    {table : alloc.vec.Vec witness.ValFact} (tableAt : facts.vals.val[fi]? = some table)
    {index : Nat} {arg param : ssa.ValId} {value : FullVal}
    (argAt : args[index]? = some arg) (paramAt : entry.params.val[index]? = some param)
    (known : gamma (getP callerFacts arg) (factValue value)) :
    gamma (getP table.val param) (factValue value) := by
  obtain ⟨g, row, actualCallee, actualEntry, _, checks⟩ := checked
  cases Option.some.inj (actualCallee.symm.trans calleeAt)
  cases Option.some.inj (actualEntry.symm.trans entryAt)
  obtain ⟨inArgs, asArg⟩ := List.getElem?_eq_some_iff.mp argAt
  obtain ⟨inParams, asParam⟩ := List.getElem?_eq_some_iff.mp paramAt
  obtain ⟨inTable, comparison⟩ := checks index inArgs inParams
  have selected : facts.vals.val[fi] = table :=
    Option.some.inj ((List.getElem?_eq_getElem inTable).symm.trans tableAt)
  rw [selected, asArg, asParam] at comparison
  exact leq_sound _ _ (by rw [leq_eq, comparison]) _ known

/-- The checked fact for the selected arm's argument covers the corresponding
parameter on entry to the destination block. -/
theorem checked_edge_parameter_value {f : ssa.SsaFunction} {target : Nat}
    {row : ssa.SsaBlock} {args : List ssa.ValId} {refinement : Option opt.facts.EdgeRefine}
    {table : Slice witness.ValFact}
    (checked : FactsCheckProofs.EdgeOK f target args refinement table)
    (targetAt : f.blocks.val[target]? = some row)
    {index : Nat} {arg param : ssa.ValId} {value : FullVal}
    (argAt : args[index]? = some arg) (paramAt : row.params.val[index]? = some param)
    (known : ∀ fact, FactsCheckProofs.argFact refinement table arg = ok fact → gamma fact (factValue value)) :
    gamma (getP table.val param) (factValue value) := by
  obtain ⟨actual, found, _, checks⟩ := checked
  cases Option.some.inj (found.symm.trans targetAt)
  obtain ⟨inArgs, asArg⟩ := List.getElem?_eq_some_iff.mp argAt
  obtain ⟨inParams, asParam⟩ := List.getElem?_eq_some_iff.mp paramAt
  obtain ⟨fact, selected, comparison⟩ := checks index inArgs inParams
  rw [asArg] at selected
  rw [asParam] at comparison
  exact leq_sound _ _ (by rw [leq_eq, comparison]) _ (known fact selected)

private theorem direct_return_fact_getD (facts : opt.facts.Facts) (fn index : Nat) :
    directReturnFact facts.rets.deref fn index = (retsOf facts fn).getD index .Any := by
  unfold directReturnFact retsOf
  rw [BeamcProofs.Ssa.deref_val]
  cases facts.rets.val[fn]? <;> simp [List.getD_eq_getElem?_getD]

/-- Accepted return checks transport the fact for the actual operand to the
return row consumed by production direct calls. -/
theorem checked_return_value {core : ssa.SsaProgram} {facts : opt.facts.Facts} {fn : Nat}
    {outputs : alloc.vec.Vec ssa.ValId}
    (checked : TermOK core fn (.Return outputs) facts)
    {index : Nat} {id : ssa.ValId} {value : FullVal} (atResult : outputs.val[index]? = some id)
    (known : gamma (getP (FactsCheckProofs.valsOf facts fn) id) (factValue value)) :
    gamma (directReturnFact facts.rets.deref fn index) (factValue value) := by
  rw [direct_return_fact_getD]
  by_cases inReturns : index < (retsOf facts fn).length
  · obtain ⟨inResults, resultAt⟩ := List.getElem?_eq_some_iff.mp atResult
    have compared := checked index inResults inReturns
    rw [resultAt] at compared
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inReturns, Option.getD_some]
    exact leq_sound _ _ (by rw [leq_eq, compared]) _ known
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt inReturns)]
    trivial

/-- A direct tail call passes on the return value within the original caller's
claim by the exact return-lattice comparison checked on that terminator. -/
theorem checked_tail_return_value {core : ssa.SsaProgram} {facts : opt.facts.Facts}
    {fn index : Nat} {callee : ssa.FuncId} {arguments : alloc.vec.Vec ssa.ValId}
    (checked : TermOK core fn (.TailCallDirect callee arguments) facts)
    (located : callee.val < core.functions.val.length) {value : FullVal}
    (known : gamma (directReturnFact facts.rets.deref callee.val index) (factValue value)) :
    gamma (directReturnFact facts.rets.deref fn index) (factValue value) := by
  rw [direct_return_fact_getD] at known ⊢
  by_cases inReturns : index < (retsOf facts fn).length
  · have compared := (checked located).2 index inReturns
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inReturns, Option.getD_some]
    exact leq_sound _ _ (by rw [leq_eq, compared]) _ known
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt inReturns)]
    trivial

end BeamcProofs.Opt.FullPassSound.Fold
