import BeamcProofs.Opt.FullPassSound.Fold.ConditionOrigin
import BeamcProofs.Opt.FullPassSound.Gvn.ScopedExecution

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (blockPc operand)
open Gvn (instructionCount)
open FactsProofs (gamma)

/-- The actual taken branch reads its condition at the verified source
terminator and uses the comparison operands from that same activation. -/
theorem reference_taken_branch_facts {program : Program} {original staged : ssa.SsaFunction}
    {base row : Nat} {defs : alloc.vec.Vec opt.cfg.DefSite} {block : ssa.SsaBlock}
    {values : Slice witness.ValFact} {runtime : Runtime World} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {state : State World}
    (code : Gvn.ReferenceFunctionCode program original base)
    (verified : ssa.verify.verify_code original = ok 0#u8)
    (rowFit : original.blocks.val.length ≤ 2 ^ 32)
    (codeFit : instructionCount original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments original = ok g → g.slist.val.length < 2 ^ 32)
    (definitions : opt.cfg.def_sites original = ok defs)
    (origins : ComparisonOrigins original staged)
    (atRow : original.blocks.val[row]? = some block)
    (pc : state.frame.point.pc = blockPc original base row + block.instrs.val.length)
    (history : Gvn.ReferenceRun code.cfg runtime program process args callers state)
    (known : ∀ {id fact value}, Gvn.ReferenceValueInScope code id state.frame.point.pc →
      (operand code.entry.params.val id).read state.frame.regs = some value →
      opt.facts.get values id = ok fact → gamma fact (factValue value))
    {cond yes no : U32} {ys ns : alloc.vec.Vec ssa.ValId} {taken : Bool}
    (terminal : block.term = .Branch cond yes ys no ns)
    (read : (operand code.entry.params.val cond).read state.frame.regs = some (.bool taken))
    {edge : opt.facts.EdgeRefine}
    (computed : opt.facts.refine_edge staged defs.deref values cond taken = ok edge) :
    edge.feasible = true ∧ ValidEdgeFacts
      (fun id value => (operand code.entry.params.val id).read state.frame.regs = some value) edge := by
  obtain ⟨actual, _, lowered⟩ := code.terminator_at atRow
  have branchCode := lowered
  rw [terminal] at branchCode
  obtain ⟨first, second, _, _, shape⟩ := lower_reference_branch branchCode
  have operandAt : operand code.entry.params.val cond ∈ controlOperands actual := by
    rw [shape]
    exact List.mem_cons_self
  have scope := code.terminator_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit edgesFit atRow lowered operandAt
  rw [← pc] at scope
  have atCond : BranchReads (fun id value =>
      (operand code.entry.params.val id).read state.frame.regs = some value) cond taken :=
    fun _ found => Option.some.inj (found.symm.trans read)
  obtain ⟨relation, compared⟩ := refine_edge_reads_relation atCond (fun _ => known scope read) computed
  obtain ⟨holds, operandScope⟩ := reference_condition_relation code verified rowFit codeFit edgesFit definitions origins
    compared scope history read
  exact actual_taken_edge read compared holds (fun required witness readFact => by
    rcases required with rfl | member
    · exact known scope witness readFact
    · exact known (operandScope _ member) witness readFact) computed

/-- The actual taken branch reads its condition at the verified source
terminator and uses the comparison operands from that same activation. -/
theorem reference_branch_facts {program : Program} {original staged : ssa.SsaFunction}
    {base row : Nat} {defs : alloc.vec.Vec opt.cfg.DefSite} {block : ssa.SsaBlock}
    {values : Slice witness.ValFact} {runtime : Runtime World} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {state : State World}
    (code : Gvn.ReferenceFunctionCode program original base)
    (verified : ssa.verify.verify_code original = ok 0#u8)
    (rowFit : original.blocks.val.length ≤ 2 ^ 32)
    (codeFit : instructionCount original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments original = ok g → g.slist.val.length < 2 ^ 32)
    (definitions : opt.cfg.def_sites original = ok defs)
    (origins : ComparisonOrigins original staged)
    (atRow : original.blocks.val[row]? = some block)
    (pc : state.frame.point.pc = blockPc original base row + block.instrs.val.length)
    (history : Gvn.ReferenceRun code.cfg runtime program process args callers state)
    (branchRead : ∀ {cond yes no : U32} {ys ns : alloc.vec.Vec ssa.ValId},
      block.term = .Branch cond yes ys no ns →
      ∃ taken : Bool, (operand code.entry.params.val cond).read state.frame.regs = some (.bool taken))
    (known : ∀ {id fact value}, Gvn.ReferenceValueInScope code id state.frame.point.pc →
      (operand code.entry.params.val id).read state.frame.regs = some value →
      opt.facts.get values id = ok fact → gamma fact (factValue value)) :
    BranchFeasible staged defs.deref values code.entry.params.val state.frame.regs block.term := by
  apply branch_feasible_of_edge
  intro cond yes no ys ns terminal
  obtain ⟨taken, read⟩ := branchRead terminal
  exact ⟨taken, read, fun _ computed =>
    (reference_taken_branch_facts code verified rowFit codeFit edgesFit definitions origins atRow pc
      history known terminal read computed).1⟩

end BeamcProofs.Opt.FullPassSound.Fold
