import BeamcProofs.Opt.FullPassSound.Gvn.ScopedExecution
import BeamcProofs.Opt.FullPassSound.Gvn.Coordinates
import BeamcProofs.Opt.FullPassSound.Gvn.ReachableHistory
import BeamcProofs.Sim.SsaToMach.LowerRtLiteralPlan

namespace BeamcProofs.Sim.SsaToMach.LowerRtLiteralEntry

open Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound Gvn BeamcProofs.Opt.Extracted
open CoreToFullSsa (blockPc slot operand)
open BeamcProofs.Spec FullMachine FullSsa

theorem linked_literal_translation {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {dst : ssa.ValId} {lit : U32} {link : CoreToFullSsa.Link}
    {actual : Block}
    (translated : CoreToFullSsa.instr f base entry (.ConstLiteral dst lit) link = some actual) :
    ∃ value, link.literal lit.val = some value ∧
      actual = .prim ⟨.move, [.constant value], [slot entry dst], none⟩ := by
  change (do
    let .Term ← f.val_types.val[dst.val]? | none
    let value ← link.literal lit.val
    return .prim ⟨.move, [.constant value], [slot entry dst], none⟩) = some actual at translated
  cases typed : f.val_types.val[dst.val]? with
  | none => simp [typed] at translated
  | some kind =>
    cases kind <;> simp only [typed] at translated
    all_goals try cases translated
    cases resolved : link.literal lit.val with
    | none => simp [resolved] at translated
    | some value =>
      have lowered : some (.prim ⟨.move, [.constant value], [slot entry dst], none⟩) = some actual := by
        simpa [resolved] using translated
      exact ⟨value, rfl, (Option.some.inj lowered).symm⟩

/-- On a reference execution from the function entry, a linked literal
definition still holds its literal at every verified read of its SSA value. -/
theorem literal_at_read {World : Type} {runtime : Runtime World} {program : FullSsa.Program}
    {f : ssa.SsaFunction} {base : Nat} {row column : U32} {origin : ssa.SsaBlock}
    {dst : ssa.ValId} {lit : U32} {process : Process World} {args : List FullVal}
    {callers : List Continuation} {state : State World}
    (code : ReferenceFunctionCode program f base)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (originAt : f.blocks.val[row.val]? = some origin)
    (literalAt : origin.instrs.val[column.val]? = some (.ConstLiteral dst lit))
    (scope : ReferenceValueInScope code dst state.frame.point.pc)
    (reached : ReferenceRun code.cfg runtime program process args callers state) :
    ∃ value, code.link.literal lit.val = some value ∧
      (operand code.entry.params.val dst).read state.frame.regs = some value := by
  obtain ⟨writer, atWriter, dominates⟩ := scope
  have defines : dst ∈ verifierDestinations (.ConstLiteral dst lit) := by
    simp [verifierDestinations]
  have atLiteral : ReferenceWriteSite f base dst (blockPc f base row.val + (column.val + 1)) :=
    ReferenceWriteSite.instruction originAt literalAt defines
  have same := atWriter.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits) atLiteral
  subst writer
  have baseBefore : base ≤ blockPc f base row.val := by
    by_cases zero : row.val = 0
    · simp [blockPc, zero]
    · exact (CoreToFullSsa.blockPc_pos (Nat.pos_of_ne_zero zero)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp originAt).1)).le
  have necessary : ¬PathAvoids (CfgSuccessor code.cfg)
      (blockPc f base row.val + (column.val + 1)) base state.frame.point.pc :=
    dominates.resolve_left (by omega)
  obtain ⟨_, _, translated⟩ := code.instruction_at originAt literalAt
  obtain ⟨value, found, rfl⟩ := linked_literal_translation translated
  have reads : ReadsVerifierOperands (.ConstLiteral dst lit) code.entry.params.val [.constant value] := by
    intro _ _ index used
    simp [operandSlots] at used
  have stable := code.cached_at_dominated_use (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits edgesFit originAt literalAt
    translated defines rfl rfl reads necessary reached
  obtain ⟨values, stored, atProcess, read, present, evaluated⟩ := stable.result
  have sameArgs : values = [value] := by simpa [Operand.read] using read.symm
  subst values
  change PrimOutcome.values [value] atProcess [] = PrimOutcome.values [stored] atProcess [] at evaluated
  have sameValue : value = stored := by simpa using (PrimOutcome.values.inj evaluated).1
  exact ⟨value, found, by simpa [operand, Operand.read, ← sameValue] using present⟩

/-- A physical read in either a linked instruction or a terminator observes
the literal in an activation reachable from its checked function entry. -/
theorem literal_at_linked_read {World : Type} {runtime : Runtime World} {program : FullSsa.Program}
    {f : ssa.SsaFunction} {base : Nat} {row column : U32} {origin : ssa.SsaBlock}
    {dst : ssa.ValId} {lit : U32} {process : Process World} {args : List FullVal}
    {callers : List Continuation} {state : State World} {actual : Block}
    (code : ReferenceFunctionCode program f base)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (originAt : f.blocks.val[row.val]? = some origin)
    (literalAt : origin.instrs.val[column.val]? = some (.ConstLiteral dst lit))
    (reached : ReachableReferenceRun code.cfg runtime program process args callers state)
    (atUse : (program.blocks state.currentModule)[state.frame.point.pc]? = some actual)
    (used : operand code.entry.params.val dst ∈ Compaction.blockOperands actual) :
    ∃ value, code.link.literal lit.val = some value ∧
      (operand code.entry.params.val dst).read state.frame.regs = some value := by
  have history := reached.run
  rw [history.functionRun.inModule] at atUse
  obtain ⟨block, found, location⟩ :=
    code.instruction_location (history.functionRun.inFunction code.closed)
  have same := Option.some.inj (atUse.symm.trans found)
  subst actual
  apply literal_at_read code accepted fits edgesFit originAt literalAt _ history
  cases location with
  | instruction row column body source actual rowAt columnAt pcAt translated =>
    rw [pcAt]
    exact code.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits edgesFit rowAt columnAt translated used
  | terminator row body term rowAt pcAt translated =>
    rw [pcAt]
    exact code.terminator_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits edgesFit rowAt translated used

/-- For a move returned by the production planner, reachability and the
source verifier suffice to recover the literal in any actual linked read. -/
theorem planned_literal_at_linked_read {World : Type} {runtime : Runtime World}
    {program : FullSsa.Program} {f : ssa.SsaFunction} {base : Nat}
    {moves : alloc.vec.Vec BeamcCore.LowerRt.LiteralPlacementModel.Move}
    {flags : alloc.vec.Vec Bool} {move : BeamcCore.LowerRt.LiteralPlacementModel.Move}
    {process : Process World} {args : List FullVal}
    {callers : List Continuation} {state : State World} {actual : Block}
    (code : ReferenceFunctionCode program f base)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (rowsFit : f.blocks.val.length ≤ 2 ^ 32)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (large : BeamcCore.LowerRt.lower_rt.literal_placement.has_large_pool f = ok true)
    (planned : BeamcCore.LowerRt.lower_rt.literal_placement.plan f = ok (moves, flags))
    (chosen : move ∈ moves.val)
    (reached : ReachableReferenceRun code.cfg runtime program process args callers state)
    (atUse : (program.blocks state.currentModule)[state.frame.point.pc]? = some actual)
    (used : operand code.entry.params.val move.2.2.1 ∈ Compaction.blockOperands actual) :
    ∃ value, code.link.literal move.2.2.2.val = some value ∧
      (operand code.entry.params.val move.2.2.1).read state.frame.regs = some value := by
  obtain ⟨_, _, origins, _, _⟩ := LowerRtLiteralPlan.plan_moves large planned
  obtain ⟨origin, body, rowAt, literalPresent, _, _⟩ := origins move chosen
  obtain ⟨position, found⟩ := List.mem_iff_getElem?.mp literalPresent
  have rowFits := (List.getElem?_eq_some_iff.mp rowAt).1.trans_le rowsFit
  have width : body.instrs.val.length ≤ instructionCount f.blocks.val :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨body, List.mem_of_getElem? rowAt, rfl⟩)
  have indexFits := (List.getElem?_eq_some_iff.mp found).1.trans_le width |>.trans fits
  let row : U32 := UScalar.ofNatCore origin.val (by simpa only [UScalarTy.U32_numBits_eq] using rowFits)
  let column : U32 := UScalar.ofNatCore position (by simpa only [UScalarTy.U32_numBits_eq] using indexFits)
  have rowVal : row.val = origin.val := UScalar.ofNatCore_val_eq ..
  have columnVal : column.val = position := UScalar.ofNatCore_val_eq ..
  exact literal_at_linked_read code accepted fits edgesFit (rowVal.symm ▸ rowAt)
    (columnVal.symm ▸ found) reached atUse used

end BeamcProofs.Sim.SsaToMach.LowerRtLiteralEntry
