import BeamcProofs.Opt.FullPassSound.Fold.ParameterEdges
import BeamcProofs.Opt.FullPassSound.Fold.RederiveParameters

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (cast_usize)
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand)
open Licm (SourcePoint cfg_reachable_of_path)

variable {program : Program} {f : ssa.SsaFunction} {base : Nat}
  {code : ReferenceFunctionCode program f base} {runtime : Runtime World} {fi : Usize}
  {graph : opt.cfg.Cfg} {row : Usize} {block : ssa.SsaBlock} {defs : alloc.vec.Vec opt.cfg.DefSite}
  {incoming : Dce.IncomingEdges}

/-- The production predecessor join receives an exact witness from each
reachable parameter write, including the refined facts for the selected arm. -/
theorem reference_parameter_transfer
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (codeFit : instructionCount f.blocks.val < 2 ^ 32)
    (rowsFit : f.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (built : opt.cfg.build f = ok graph) (orderFit : graph.rpo.val.length < 2 ^ 32)
    (definitions : opt.cfg.def_sites f = ok defs)
    (predecessors : opt.rewrite.in_edges f = ok incoming)
    (nonentry : row ≠ 0#usize)
    (located : f.blocks.val[row.val]? = some block) :
    ParameterTransfer (ReferenceSlotValues code runtime fi) fi f graph defs incoming row block := by
  intro facts k param entries known atEntries atParameter
  have inside := (List.getElem?_eq_some_iff.mp located).1
  let rowId : U32 := UScalar.ofNatCore row.val (inside.trans rowsFit)
  have rowNumber : rowId.val = row.val := UScalar.ofNatCore_val_eq ..
  have atRow : f.blocks.val[rowId.val]? = some block := by rwa [rowNumber]
  have notEntry : rowId ≠ 0#u32 := by
    intro equal
    apply nonentry
    apply UScalar.eq_of_val_eq
    exact rowNumber.symm.trans (congrArg UScalar.val equal)
  have supported : ∀ b ∈ f.blocks.val, Dce.noSwitch b.term := by
    intro b member
    obtain ⟨index, atBlock⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨actual, _, lowered⟩ := code.terminator_at atBlock
    cases opcode : b.term
    case Switch => rw [opcode] at lowered; cases lowered
    all_goals trivial
  obtain ⟨_, _, listedEdges⟩ := Dce.production_incoming_edges rowsFit.le supported predecessors
  let realized (edge : U32 × U32) (value : FullVal) : Prop :=
    ∃ (before : State World) (initial : Process World) (args : List FullVal)
      (callers : List Continuation) (sourcePoint : SourcePoint f)
      (arguments : alloc.vec.Vec ssa.ValId) (input : ssa.ValId),
      edge.1 = sourcePoint.row ∧
      Extracted.Reaches graph.succs sourcePoint.row.val ∧
      ProgramReachable runtime program before ∧
      ReachableReferenceRun code.cfg runtime program initial args callers before ∧
      before.frame.point.pc = blockPc f base sourcePoint.row.val + sourcePoint.block.instrs.val.length ∧
      (edge.2, rowId, arguments) ∈ Dce.referenceArms sourcePoint.block.term ∧
      opt.rewrite.edge_arg f sourcePoint.row edge.2 k = ok (some input) ∧
      (operand code.entry.params.val input).read before.frame.regs = some value ∧
      ReferenceValueInScope code input before.frame.point.pc ∧
      (∀ {cond yes no : U32} {ys ns : alloc.vec.Vec ssa.ValId},
        sourcePoint.block.term = .Branch cond yes ys no ns →
        ∃ taken : Bool, edge.2 = (if taken then opt.ir.ARM_THEN else opt.ir.ARM_ELSE) ∧
          (operand code.entry.params.val cond).read before.frame.regs = some (.bool taken))
  refine ⟨realized, ?_, ?_⟩
  · rintro ⟨pred, arm⟩ value
      ⟨before, initial, args, callers, sourcePoint, arguments, input, rfl, reached, reachable,
        history, pc, listed, edgeArg, read, scope, taken⟩
    refine ⟨cfg_reachable_of_path built orderFit reached, input, edgeArg, ?_⟩
    intro values candidate fetched computed
    have rowRead := vector_index.mp fetched
    have valid {id : ssa.ValId} {fact : witness.ValFact} {v : FullVal}
        (within : ReferenceValueInScope code id before.frame.point.pc)
        (observed : (operand code.entry.params.val id).read before.frame.regs = some v)
        (gets : opt.facts.get values.deref id = ok fact) : FactsProofs.gamma fact (factValue v) :=
      reference_slot_fact (initial := initial) (args := args) known rowRead reachable history within observed gets
    refine fold_edge_fact_holds (reads := fun id v =>
      (operand code.entry.params.val id).read before.frame.regs = some v)
      sourcePoint.atRow ?_ read (fun _ => valid scope read) computed
    intro refined computedArm
    cases terminal : sourcePoint.block.term <;> simp [terminal, Dce.referenceArms] at listed
    case Jump dest args =>
      obtain ⟨rfl, _, _⟩ := listed
      apply edge_initial
      simpa only [terminal, opt.facts.refine_arm] using computedArm
    case Branch cond yes ys no ns =>
      obtain ⟨test, rfl, observed⟩ := taken terminal
      rw [terminal, refine_branch_arm] at computedArm
      have origins : ComparisonOrigins f f := fun atBlock atInstruction _ => ⟨_, atBlock, atInstruction⟩
      exact reference_taken_branch_facts code verified rowsFit.le codeFit edgesFit definitions origins
        sourcePoint.atRow pc history.run valid terminal observed computedArm
  · intro value observed
    obtain ⟨before, after, initial, args, callers, sourcePoint, reached, reachable, history, pc, arrival,
      normal, takes, stored⟩ :=
      reference_parameter_origin (code := code) verified codeFit built rowsFit notEntry atRow
        (List.mem_of_getElem? atParameter) observed
    obtain ⟨arm, arguments, input, listed, edgeArg, _, read, scope, taken⟩ :=
      reference_parameter_input (code := code) (origin := sourcePoint) verified codeFit edgesFit
        history.run.functionRun.inModule pc atRow arrival normal takes atParameter stored
    have armAt := (Dce.lists_reference_arm (supported _ (List.mem_of_getElem? sourcePoint.atRow))).mpr
      ⟨arguments, listed⟩
    have isIncoming := (listedEdges row.val (sourcePoint.row, arm)).mpr
      ⟨inside, (List.getElem?_eq_some_iff.mp sourcePoint.atRow).1, sourcePoint.block, rowId,
        sourcePoint.atRow, rowNumber, armAt⟩
    have isMember : (sourcePoint.row, arm) ∈ entries.val := by
      simpa only [Dce.incomingAt, atEntries, Option.map_some, Option.getD_some] using isIncoming
    exact ⟨(sourcePoint.row, arm), isMember, before, initial, args, callers, sourcePoint, arguments, input,
      rfl, reached, reachable, history, pc, listed, edgeArg, read, scope, taken⟩

end BeamcProofs.Opt.FullPassSound.Fold
