import BeamcProofs.Opt.FullPassSound.Fold.CheckedCallFacts
import BeamcProofs.Opt.FullPassSound.Fold.ParameterEdges
import BeamcProofs.Opt.FullPassSound.Fold.ScopedFacts
import BeamcProofs.Opt.FullPassSound.Gvn.ScopedExecution

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand)
open FactsCheckProofs (retsOf valsOf TermOK)

/-- The checked return row constrains the actual result tuple, in its
original production order. -/
def ReturnedFacts (facts : opt.facts.Facts) (fi : Nat) (results : List FullVal) : Prop :=
  ∀ {index : Nat} {value : FullVal}, results[index]? = some value →
    FactsProofs.gamma (directReturnFact facts.rets.deref fi index) (factValue value)

theorem ScopedFacts.return_values
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Nat}
    {program : Program} {f : ssa.SsaFunction} {base row : Nat}
    {code : ReferenceFunctionCode program f base} {block : ssa.SsaBlock}
    {outputs : alloc.vec.Vec ssa.ValId} {before : State World} {results : List FullVal}
    {values : alloc.vec.Vec witness.ValFact}
    (verified : ssa.verify.verify_code f = .ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = .ok graph → graph.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atPc : before.frame.point.pc = blockPc f base row + block.instrs.val.length)
    (terminator : block.term = .Return outputs)
    (factsAt : facts.vals.val[fi]? = some values)
    (known : ScopedFacts code values.deref before.frame.point.pc before.frame.regs)
    (checked : TermOK core fi block.term facts)
    (reads : (outputs.val.map (operand code.entry.params.val)).mapM (Operand.read before.frame.regs) = some results) :
    ReturnedFacts facts fi results := by
  intro index value resultAt
  have width := (List.mapM_eq_some_iff_forall₂.mp reads).length_eq
  rw [List.length_map] at width
  have inside : index < outputs.val.length := width.symm ▸ (List.getElem?_eq_some_iff.mp resultAt).1
  let id := outputs.val[index]
  have idAt : outputs.val[index]? = some id := List.getElem?_eq_getElem inside
  have argument : (outputs.val.map (operand code.entry.params.val))[index]? =
      some (operand code.entry.params.val id) := by rw [List.getElem?_map, idAt, Option.map_some]
  have observed := argument_read_at reads argument resultAt
  have lowered : CoreToFullSsa.term f base code.entry.params.val code.resolve block.term code.link =
      some (.retMany (outputs.val.map (operand code.entry.params.val))) := by
    rw [terminator]
    rfl
  have uses : operand code.entry.params.val id ∈ controlOperands
      (.retMany (outputs.val.map (operand code.entry.params.val))) :=
    List.mem_of_getElem? argument
  have scope := code.terminator_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits edgesFit atRow lowered uses
  rw [← atPc] at scope
  have actual := known scope observed
  rw [FactsCheckProofs.deref_val] at actual
  rw [terminator] at checked
  apply checked_return_value checked idAt
  simpa only [valsOf, factsAt, Option.map_some, Option.getD_some] using actual

/-- Direct tail calls preserve the pending return contract by the checker's
exact return-table comparison. -/
theorem ReturnedFacts.tail_direct {core : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Nat}
    {callee : ssa.FuncId} {arguments : alloc.vec.Vec ssa.ValId} {values : List FullVal}
    (returned : ReturnedFacts facts callee.val values)
    (checked : TermOK core fi (.TailCallDirect callee arguments) facts)
    (located : callee.val < core.functions.val.length) :
    ReturnedFacts facts fi values := by
  intro index value atValue
  exact checked_tail_return_value checked located (returned atValue)

/-- A downgraded function or a dynamic tail call has only unrestricted
return claims. Such a return need not resolve to a particular callee. -/
theorem ReturnedFacts.any {facts : opt.facts.Facts} {fi : Nat} {values : List FullVal}
    (unrestricted : ∀ x ∈ retsOf facts fi, x = .Any) :
    ReturnedFacts facts fi values := by
  intro index value _
  unfold directReturnFact
  rw [FactsCheckProofs.deref_val]
  cases atRow : facts.rets.val[fi]? with
  | none => trivial
  | some table =>
    change FactsProofs.gamma (table.val[index]?.getD .Any) (factValue value)
    cases found : table.val[index]? with
    | none =>
      trivial
    | some fact =>
      have eq := unrestricted fact (by
        simpa only [retsOf, atRow, Option.map_some, Option.getD_some] using List.mem_of_getElem? found)
      rw [Option.getD_some, eq]
      trivial

end BeamcProofs.Opt.FullPassSound.Fold
