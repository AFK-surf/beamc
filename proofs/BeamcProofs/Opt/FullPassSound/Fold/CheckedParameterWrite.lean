import BeamcProofs.Opt.FullPassSound.Fold.ParameterEdges
import BeamcProofs.Opt.FullPassSound.Fold.ReachableBranch
import BeamcProofs.Opt.FullPassSound.Fold.CheckedCallFacts
import BeamcProofs.Opt.FullPassSound.Fold.ScopedFacts
import BeamcProofs.Opt.FullPassSound.Fold.RederiveParameters

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)
open Licm (SourcePoint)
open FactsCheckProofs (argFact armArgs EdgesOK get_eq getP)

private theorem checker_arm_args {original : ssa.SsaTerm} {arm row : U32}
    {args : alloc.vec.Vec ssa.ValId} (listed : (arm, row, args) ∈ Dce.referenceArms original) :
    armArgs original arm = args.val := by
  cases original <;> simp [Dce.referenceArms] at listed
  · obtain ⟨rfl, _, rfl⟩ := listed
    simp [armArgs]
  · have distinct : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by simp [opt.ir.ARM_ELSE, opt.ir.ARM_THEN, ssa.TERM_ARM_ELSE, ssa.TERM_ARM_THEN]
    rcases listed with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
    · simp [armArgs]
    · simp [armArgs, distinct]

/-- A successful branch or jump writes the fact checked on its actual
selected arm, including when two arms share the destination. -/
theorem checked_reference_parameter_write {program : Program} {runtime : Runtime World}
    {f : ssa.SsaFunction} {base : Nat} {code : ReferenceFunctionCode program f base}
    {origin : SourcePoint f} {before after : State World} {writes : List Nat}
    {initial : Process World} {args : List FullVal} {callers : List Continuation}
    {row : U32} {block : ssa.SsaBlock} {values : Slice witness.ValFact}
    {defs : alloc.vec.Vec opt.cfg.DefSite}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (codeFit : instructionCount f.blocks.val < 2 ^ 32) (rowsFit : f.blocks.val.length ≤ 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (definitions : opt.cfg.def_sites f = ok defs)
    (history : ReferenceRun code.cfg runtime program initial args callers before)
    (pc : before.frame.point.pc = blockPc f base origin.row.val + origin.block.instrs.val.length)
    (atRow : f.blocks.val[row.val]? = some block)
    (arrives : after.frame.point.pc = blockPc f base row.val)
    (normal : row ∈ BeamcProofs.Ssa.termTargets origin.block.term)
    (moves : ReferenceTransfer runtime program before after writes)
    (checked : EdgesOK f defs.deref values origin.block.term)
    (known : ScopedFacts code values before.frame.point.pc before.frame.regs)
    {k : Usize} {param : ssa.ValId} {value : FullVal}
    (atParam : block.params.val[k.val]? = some param)
    (stored : after.frame.regs (slot code.entry.params.val param) = some value) :
    FactsProofs.gamma (getP values.val param) (factValue value) := by
  obtain ⟨arm, arguments, input, listed, _, inputAt, read, scope, taken⟩ :=
    reference_parameter_input (code := code) (origin := origin) verified codeFit edgesFit
      history.functionRun.inModule pc atRow arrives normal moves atParam stored
  obtain ⟨arms, enumerated, validations⟩ := checked
  obtain ⟨_, _, lowered⟩ := code.terminator_at origin.atRow
  have declared := (Dce.listed_reference_arm lowered enumerated).mpr ⟨arguments, listed⟩
  obtain ⟨index, onArm⟩ := List.mem_iff_getElem?.mp declared
  obtain ⟨inside, exactArm⟩ := List.getElem?_eq_some_iff.mp onArm
  obtain ⟨refined, computed, admitEdge⟩ := validations index inside
  rw [exactArm] at computed admitEdge
  have inputKnown {id : ssa.ValId} {fact : witness.ValFact} {v : FullVal}
      (available : ReferenceValueInScope code id before.frame.point.pc)
      (readValue : (operand code.entry.params.val id).read before.frame.regs = some v)
      (gets : opt.facts.get values id = ok fact) : FactsProofs.gamma fact (factValue v) := by
    rw [get_eq] at gets
    cases Result.ok_injective gets
    exact known available readValue
  have armValid : refined.feasible = true ∧ ValidEdgeFacts
      (fun id v => (operand code.entry.params.val id).read before.frame.regs = some v) refined := by
    cases terminal : origin.block.term <;> simp [terminal, Dce.referenceArms] at listed
    case Jump dest args =>
      obtain ⟨rfl, _, _⟩ := listed
      apply edge_initial
      simpa only [terminal, opt.facts.refine_arm] using computed
    case Branch cond yes ys no ns =>
      obtain ⟨test, rfl, observed⟩ := taken terminal
      rw [terminal, refine_branch_arm] at computed
      have origins : ComparisonOrigins f f := fun atBlock atInstruction _ => ⟨_, atBlock, atInstruction⟩
      exact reference_taken_branch_facts code verified rowsFit codeFit edgesFit definitions origins
        origin.atRow pc history inputKnown terminal observed computed
  have edge := admitEdge armValid.1
  rw [checker_arm_args listed] at edge
  exact checked_edge_parameter_value edge atRow inputAt atParam
    (fun fact learned => edge_arg_value armValid.2 read (fun _ => inputKnown scope read) learned)

end BeamcProofs.Opt.FullPassSound.Fold
