import BeamcProofs.Opt.FullPassSound.Licm.SelectedEdge
import BeamcProofs.Opt.FullPassSound.Licm.LinearStep
import BeamcProofs.Opt.FullPassSound.Licm.CodeShape

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (edgeOf)
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (blockPc instr edge slot operand)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

theorem RoundActivation.unchanged_read {insertion : LinkedInsertion linked}
    {old new : State World} {masks : List (Nat → Bool)}
    (active : RoundActivation linked runtime old)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks old (withBudget new old.process.reds))
    (different : active.start ≠ selectedEntry linked) (arg : Operand) :
    arg.read new.frame.regs = arg.read old.frame.regs :=
  (same.frame.registers.read (operand := arg) (fun _ _ => by simp [LinkedInsertion.maskAt, different])).symm

theorem RoundActivation.unchanged_instruction {insertion : LinkedInsertion linked}
    (conditions : RoundConditions insertion runtime)
    {old new : State World} {masks : List (Nat → Bool)} {body : Block}
    (active : RoundActivation linked runtime old)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks old (withBudget new old.process.reds))
    (different : active.start ≠ selectedEntry linked)
    (read : (source.blocks old.currentModule)[old.frame.point.pc]? = some body) :
    (target.blocks new.currentModule)[new.frame.point.pc]? =
      some (rewriteBlock (roundLayout linked.edit round.candidates.val old.currentModule) id body) := by
  obtain ⟨actual, found, position⟩ := active.location
  have equal := Option.some.inj (found.symm.trans read)
  subst actual
  have machine := active.unchanged_code (linked.linked_closures conditions.instructionsFit conditions.rowsFit)
    different position
  have pc : new.frame.point.pc = roundLayout linked.edit round.candidates.val old.currentModule old.frame.point.pc :=
    congrArg Point.pc same.point
  have moduleAt : new.currentModule = old.currentModule := same.moduleAtom
  rwa [moduleAt, pc]

theorem RoundActivation.unchanged_linear_address {insertion : LinkedInsertion linked}
    {old new : State World} {masks : List (Nat → Bool)} {body : Block} {writes : List Nat}
    (active : RoundActivation linked runtime old)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks old (withBudget new old.process.reds))
    (different : active.start ≠ selectedEntry linked)
    (read : (source.blocks old.currentModule)[old.frame.point.pc]? = some body)
    (edge : (old.frame.point.pc + 1, writes) ∈ referenceSuccessors old.frame.point.pc body) :
    roundLayout linked.edit round.candidates.val old.currentModule (old.frame.point.pc + 1) =
      new.frame.point.pc + 1 := by
  have moduleAt : old.currentModule = active.originalFunction.mod_atom.val := active.history.functionRun.inModule
  have readAt : (source.blocks active.originalFunction.mod_atom.val)[old.frame.point.pc]? = some body := by
    rwa [← moduleAt]
  have next := (ReferenceFunctionCode.actual_edge active.before readAt edge)
  have belongs := active.before.closed.successor (active.history.functionRun.inFunction active.before.closed) next
  have pc : new.frame.point.pc = roundLayout linked.edit round.candidates.val old.currentModule old.frame.point.pc :=
    congrArg Point.pc same.point
  rw [pc]
  exact active.unchanged_next different belongs

/-- Code and operand agreement for a retained instruction in the function
edited by the round. The failing edge uses the production retarget map. -/
theorem RoundActivation.selected_instruction {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) (conditions : RoundConditions insertion runtime)
    {old new : State World} {masks : List (Nat → Bool)} {body : Block}
    (active : RoundActivation linked runtime old)
    (selected : active.start = selectedEntry linked)
    (retained : ¬ AtMovedInstruction active)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks old (withBudget new old.process.reds))
    (facts : active.registers insertion new.frame.regs)
    (read : (source.blocks old.currentModule)[old.frame.point.pc]? = some body)
    (notTerm : ∀ t, body = .control t → ¬ TerminatorCode t) :
    ∃ (before : SourcePoint round.source) (opcode : ssa.SsaInstr),
      before.pc linked.edit.referenceBase = old.frame.point.pc ∧
      before.block.instrs.val[before.column]? = some opcode ∧
      instr round.source linked.edit.referenceBase linked.original.entry.params.val opcode linked.original.link =
        some body ∧
      candidateAt round.candidates.val before.row.val before.column = false ∧
      (target.blocks new.currentModule)[new.frame.point.pc]? =
        some (rewriteInstructionExits (roundLayout linked.edit round.candidates.val old.currentModule)
          (continuationPc round.result linked.edit.referenceBase (round.redirectFrom rows.outside.val before.row.val) opcode)
          body) ∧
      (roundLayout linked.edit round.candidates.val old.currentModule (old.frame.point.pc + 1) =
        new.frame.point.pc + 1) ∧
      (∀ arg ∈ Compaction.blockOperands body, arg.read new.frame.regs = arg.read old.frame.regs) := by
  obtain ⟨_, _, history⟩ := active.selected_run selected
  have inModule : old.currentModule = round.source.mod_atom.val := history.functionRun.inModule
  have moduleTarget : new.currentModule = round.result.mod_atom.val :=
    same.moduleAtom.trans (inModule.trans (congrArg UScalar.val linked.linkCode.moduleAtom).symm)
  have newPc : new.frame.point.pc = roundLayout linked.edit round.candidates.val old.currentModule old.frame.point.pc :=
    congrArg Point.pc same.point
  obtain ⟨actual, found, located⟩ :=
    linked.original.instruction_location (history.functionRun.inFunction linked.original.closed)
  rw [inModule, found] at read
  have equal := Option.some.inj read
  subst actual
  cases located with
  | terminator row b t atRow atPc decoded =>
    exact False.elim (notTerm t rfl (lowered_terminator_shape decoded))
  | instruction row col b opcode actual atRow atCol atPc decoded =>
    have keeps := active.retained_coordinate selected retained atPc
    obtain ⟨compiled, _, original, output⟩ :=
      rows.instruction conditions.checked conditions.instructionsFit atRow atCol keeps
    have equal := Option.some.inj (original.symm.trans decoded)
    subst compiled
    have rowFits := (List.getElem?_eq_some_iff.mp atRow).1.trans conditions.rowsFit
    let rowIndex : U32 := UScalar.ofNatCore (row % 2 ^ UScalarTy.U32.numBits) (Nat.mod_lt _ (by positivity))
    have exactRow : rowIndex.val = row := by
      simp only [rowIndex, UScalar.ofNatCore_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt rowFits]
    have width := (List.getElem?_eq_some_iff.mp atCol).1
    let before : SourcePoint round.source := ⟨rowIndex, b, exactRow.symm ▸ atRow, col, width.le⟩
    refine ⟨before, opcode, ?_, atCol, decoded, ?_, ?_, ?_, ?_⟩
    · simpa only [SourcePoint.pc, before, exactRow] using atPc.symm
    · simpa only [before, exactRow] using keeps
    · rw [moduleTarget, newPc, inModule, atPc, rows.address atRow width.le]
      simpa only [before, exactRow] using output
    · rw [newPc, inModule, atPc]
      exact rows.next_address atRow width keeps
    · intro arg operand
      have pending := (facts selected).pending
      rw [atPc] at pending
      exact pending.instruction_read conditions.checked conditions.instructionsFit conditions.segmentsFit
        atRow atCol decoded operand

theorem RoundActivation.linear_coordinates {old : State World} {writes : List Nat}
    (active : RoundActivation linked runtime old)
    {before : SourcePoint round.source} {opcode : ssa.SsaInstr}
    (found : before.block.instrs.val[before.column]? = some opcode)
    (current : before.pc linked.edit.referenceBase = old.frame.point.pc)
    (retained : candidateAt round.candidates.val before.row.val before.column = false)
    (transfer : linked.original.cfg.edge old.frame.point.pc (old.frame.point.pc + 1) writes) :
    LinearCoordinates active writes := by
  intro _
  let following : SourcePoint round.source :=
    { before with column := before.column + 1, inRow := (List.getElem?_eq_some_iff.mp found).1 }
  have next : following.pc linked.edit.referenceBase = old.frame.point.pc + 1 :=
    by simpa only [SourcePoint.pc, following, ← Nat.add_assoc] using congrArg (· + 1) current
  have edgeAt : linked.original.cfg.edge (before.pc linked.edit.referenceBase) (old.frame.point.pc + 1) writes :=
    by rwa [current]
  obtain ⟨after, address, sourceTransfer⟩ :=
    ReferenceFunctionCode.source_transfer linked.original before edgeAt
  have equal := SourcePoint.pc_injective (address.trans next.symm)
  subst after
  exact ⟨before, following, current, next, transfer, sourceTransfer, retained, rfl⟩

end BeamcProofs.Opt.FullPassSound.Licm
