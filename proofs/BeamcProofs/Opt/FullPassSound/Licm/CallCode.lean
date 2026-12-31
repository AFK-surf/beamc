import BeamcProofs.Opt.FullPassSound.Licm.CallFlow
import BeamcProofs.Opt.FullPassSound.Licm.RetainedAddresses
import BeamcProofs.Opt.FullPassSound.Licm.ReusedPreheader

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (blockPc)
open BeamcProofs.Ssa (termTargets)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

private theorem option_success {α β : Type} {found : Option α} {cont : α → Option β} {result : β}
    (executes : (found >>= cont) = some result) : ∃ a, found = some a ∧ cont a = some result := by
  cases found with
  | none => cases executes
  | some a => exact ⟨a, rfl, executes⟩

private theorem lowered_nonlocal_terminator {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {resolve : ssa.FuncId → Option Nat} {link : Extracted.CoreToFullSsa.Link}
    {original : ssa.SsaTerm} {actual : Term}
    (lowered : Extracted.CoreToFullSsa.term f base entry resolve original link = some actual)
    (nonlocal : ssaLocalBlock (.control actual) = false) :
    termTargets original = [] ∧ ∀ move, mapNormalExits move original = original := by
  cases original
  case Jump row args =>
    obtain ⟨_, _, onlyJump⟩ := option_success lowered
    cases Option.some.inj onlyJump
    cases nonlocal
  case Branch a y ys n ns =>
    obtain ⟨_, _, taken⟩ := option_success lowered
    obtain ⟨_, _, branches⟩ := option_success taken
    cases Option.some.inj branches
    cases nonlocal
  case Switch => cases lowered
  all_goals exact ⟨rfl, fun _ => rfl⟩

private theorem nonlocal_preheader_exclusion (code : ReferenceFunctionCode source round.source linked.edit.referenceBase)
    {row : Nat} {block : ssa.SsaBlock} {actual : Term}
    (found : round.source.blocks.val[row]? = some block)
    (lowered : Extracted.CoreToFullSsa.term round.source linked.edit.referenceBase code.entry.params.val
      code.resolve block.term code.link = some actual)
    (nonlocal : ssaLocalBlock (.control actual) = false) :
    row ≠ round.preheader.val := by
  intro same
  subst row
  obtain ⟨reused⟩ := round.reused_details (reference_term_supported code)
    (List.getElem?_eq_some_iff.mp found).1
  have identical := Option.some.inj (found.symm.trans reused.atBlock)
  obtain ⟨_, _, args, _, _, _, shape, _, _, _⟩ := reused.source_jump code
  have noEdges := (lowered_nonlocal_terminator lowered nonlocal).1
  rw [identical, shape] at noEdges
  cases noEdges

/-- A selected frame executes the linked form of each retained call or
return, while the verifier supplies equality of all its read operands. -/
theorem RoundActivation.selected_nonlocal_code {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments round.source = ok graph → graph.slist.val.length < 2 ^ 32)
    {old new : State World} {term : Term} {masks : List (Nat → Bool)}
    (activation : RoundActivation linked runtime old) (selected : activation.start = selectedEntry linked)
    (retained : ¬ AtMovedInstruction activation)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val)
      (insertion.maskAt activation.start) masks old new)
    (facts : activation.registers insertion new.frame.regs)
    (oldAt : (source.blocks old.currentModule)[old.frame.point.pc]? = some (.control term))
    (nonlocal : ssaLocalBlock (.control term) = false) :
    (target.blocks new.currentModule)[new.frame.point.pc]? =
        some (rewriteBlock (roundLayout linked.edit round.candidates.val old.currentModule) id (.control term)) ∧
      (∀ mode, controlCallMode term = some mode → mode ≠ .tail →
        roundLayout linked.edit round.candidates.val old.currentModule (old.frame.point.pc + 1) =
          new.frame.point.pc + 1) ∧
      ∀ arg ∈ Compaction.blockOperands (.control term), arg.read new.frame.regs = arg.read old.frame.regs := by
  obtain ⟨initial, args, history⟩ := activation.selected_run selected
  have atModule : old.currentModule = round.source.mod_atom.val := history.functionRun.inModule
  have moduleNew : new.currentModule = round.result.mod_atom.val :=
    same.moduleAtom.trans (atModule.trans (congrArg UScalar.val linked.linkCode.moduleAtom).symm)
  have newPc := congrArg Point.pc same.point
  change new.frame.point.pc = roundLayout linked.edit round.candidates.val old.currentModule old.frame.point.pc at newPc
  obtain ⟨block, original, located⟩ := linked.original.instruction_location
    (history.functionRun.inFunction linked.original.closed)
  rw [atModule, original] at oldAt
  have sameBlock := Option.some.inj oldAt
  subst block
  have pending := (facts selected).pending
  cases located with
  | instruction row col b opcode actual atRow atCol atPc decoded =>
    have notMoved : candidateAt round.candidates.val row col = false := by
      cases moved : candidateAt round.candidates.val row col
      · rfl
      · obtain ⟨position, member, matchAt⟩ := List.any_eq_true.mp moved
        obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp member
        have atPair := Bool.and_eq_true_iff.mp matchAt
        exact False.elim (retained ⟨selected, index, position, atIndex,
          by rw [atPc, beq_iff_eq.mp atPair.1, beq_iff_eq.mp atPair.2]⟩)
    obtain ⟨compiled, _, sourceInstruction, targetInstruction⟩ :=
      rows.instruction checked fits atRow atCol notMoved
    have equal := Option.some.inj (sourceInstruction.symm.trans decoded)
    subst compiled
    have width := (List.getElem?_eq_some_iff.mp atCol).1
    refine ⟨?_, ?_, ?_⟩
    · rw [moduleNew, newPc, atModule, atPc, rows.address atRow width.le]
      exact targetInstruction
    · intro mode _ _
      rw [newPc, atModule, atPc]
      exact rows.next_address atRow width notMoved
    · intro arg read
      rw [atPc] at pending
      exact pending.instruction_read checked fits edgesFit atRow atCol decoded read
  | terminator row b parsed atRow atPc decoded =>
    have other := nonlocal_preheader_exclusion linked.original atRow decoded nonlocal
    have exits := lowered_nonlocal_terminator decoded nonlocal
    obtain ⟨oldTerm, newTerm, rowOut, located, _, codeOut, oldLowered, newLowered⟩ :=
      rows.terminator atRow
    rw [linked.originalResolve] at decoded
    have equal := Option.some.inj (oldLowered.symm.trans decoded)
    subst oldTerm
    have rewritten := linked.linkCode.exit (base := linked.edit.referenceBase)
      (relocated := linked.edit.referenceBase) linked.original.entry.params.val b.term exits.1
    rw [exits.2] at newLowered
    rw [newLowered, oldLowered, Option.map_some, Option.map_some, Option.map_some] at rewritten
    refine ⟨?_, ?_, ?_⟩
    · rw [moduleNew, newPc, atModule, atPc, rows.terminator_address fits rowsFit atRow located other]
      exact codeOut.trans rewritten
    · intro mode call keeps
      cases mode with
      | tail => contradiction
      | keep dst => exact False.elim (lowered_terminator_no_call_return decoded call (writes := [dst]) rfl)
      | keepMany dsts => exact False.elim (lowered_terminator_no_call_return decoded call (writes := dsts) rfl)
    · intro arg read
      rw [atPc] at pending
      rw [← linked.originalResolve] at oldLowered
      exact pending.terminator_read checked fits edgesFit atRow oldLowered read

end BeamcProofs.Opt.FullPassSound.Licm
