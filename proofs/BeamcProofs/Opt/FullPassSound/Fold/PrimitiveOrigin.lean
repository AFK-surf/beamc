import BeamcProofs.Opt.FullPassSound.Fold.RegisterHistory

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open CoreToFullSsa (blockPc slot)
open Gvn (ReachableReferenceRun ReferenceTransfer ReferenceFunctionCode ReferenceValueInScope ReferenceWriteSite
  verifierDestinations)

/-- Every observed value of a primitive's SSA destination comes from a real
successful evaluation of that instruction in the current activation. -/
theorem reference_primitive_origin {program : Program} {f : ssa.SsaFunction}
    {base row index : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {dst : ssa.ValId} {body : PrimBlock} {runtime : Runtime World} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {state : State World} {value : FullVal}
    (code : ReferenceFunctionCode program f base)
    (accepted : ssa.verify.verify_code f = ok 0#u8) (fits : Gvn.instructionCount f.blocks.val < 2 ^ 32)
    (blockAt : f.blocks.val[row]? = some block) (instructionAt : block.instrs.val[index]? = some instruction)
    (written : dst ∈ verifierDestinations instruction)
    (compiled : CoreToFullSsa.instr f base code.entry.params.val instruction code.link = some (.prim body))
    (outputs : body.replacements = [slot code.entry.params.val dst])
    (history : ReachableReferenceRun code.cfg runtime program process args callers state)
    (scope : ReferenceValueInScope code dst state.frame.point.pc)
    (seen : state.frame.regs (slot code.entry.params.val dst) = some value) :
    ∃ before after operands resultProcess trace,
      ReachableReferenceRun code.cfg runtime program process args callers before ∧
      ProgramReachable runtime program before ∧
      before.frame.point.pc = blockPc f base row + index ∧
      body.args.mapM (Operand.read before.frame.regs) = some operands ∧
      body.op.eval runtime before.currentModule before.process operands = .values [value] resultProcess trace ∧
      step runtime program before = .next trace after := by
  let produced (result : FullVal) : Prop := ∃ before after operands resultProcess trace,
    ReachableReferenceRun code.cfg runtime program process args callers before ∧
      ProgramReachable runtime program before ∧
    before.frame.point.pc = blockPc f base row + index ∧
    body.args.mapM (Operand.read before.frame.regs) = some operands ∧
    body.op.eval runtime before.currentModule before.process operands = .values [result] resultProcess trace ∧
    step runtime program before = .next trace after
  obtain ⟨writer, writeSite, dominates⟩ := scope
  have expected := ReferenceWriteSite.instruction (base := base) blockAt instructionAt written
  have writerAt := writeSite.unique (Gvn.verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits) expected
  subst writer
  have afterEntry := Gvn.instruction_continuation_after_base (base := base) (index := index)
    (List.getElem?_eq_some_iff.mp blockAt).1
  have entryDoesNotWrite (equal : blockPc f base row + (index + 1) = code.cfg.entry) :
      ∃ result, args[slot code.entry.params.val dst]? = some result ∧ produced result := by
    change _ = base at equal
    exact False.elim (Nat.ne_of_gt afterEntry equal)
  have writerCommits {before after : State World} {writes : List Nat}
      (reached : ReachableReferenceRun code.cfg runtime program process args callers before)
      (_ : ReferenceTransfer runtime program before after writes)
      (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc writes)
      (atWriter : after.frame.point.pc = blockPc f base row + (index + 1)) :
      slot code.entry.params.val dst ∈ writes := by
    have destination : slot code.entry.params.val dst ∈ body.replacements := by simp [outputs]
    exact primitive_continuation_commits code blockAt instructionAt compiled destination
      (reached.run.functionRun.inFunction code.closed) (atWriter ▸ edge)
  have successfulWrite {before after : State World} {writes : List Nat}
      (earlier : ReachableReferenceRun code.cfg runtime program process args callers before)
      (reachable : ProgramReachable runtime program before)
      (transfer : ReferenceTransfer runtime program before after writes)
      (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc writes)
      (writesDst : slot code.entry.params.val dst ∈ writes)
      (result : FullVal) (stored : after.frame.regs (slot code.entry.params.val dst) = some result) :
      produced result := by
    have within := earlier.run.functionRun.inFunction code.closed
    have ordered := ReferenceWriteSite.instruction (base := base) blockAt instructionAt written
    have afterAt := code.write_only_at (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits ordered within edge writesDst
    have beforeAt := code.instruction_predecessor blockAt (List.getElem?_eq_some_iff.mp instructionAt).1
      within (afterAt ▸ edge)
    obtain ⟨actual, atBody, lowered⟩ := code.instruction_at blockAt instructionAt
    have located : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.prim body) := by
      rw [earlier.run.functionRun.inModule, beforeAt]
      change (program.blocks f.mod_atom.val)[blockPc f base row + index]? = _
      exact atBody.trans (congrArg some (Option.some.inj (lowered.symm.trans compiled)))
    obtain ⟨trace, noHandlers, takes⟩ := transfer.primitive located
    obtain ⟨actualStep, _, stack, _⟩ := scopedStep_next.mp takes
    have primStep : execPrim runtime before body = .next trace after := by
      simpa only [step, located, exec] using actualStep
    have next : after.frame.point.pc = before.frame.point.pc + 1 := by omega
    obtain ⟨operands, returned, resultProcess, read, runs, shape⟩ :=
      code.sequential_primitive_evaluates blockAt instructionAt compiled beforeAt next outputs
        noHandlers stack.symm primStep
    rw [shape] at stored
    change before.frame.regs.write (slot code.entry.params.val dst) returned
      (slot code.entry.params.val dst) = some result at stored
    simp only [RegFile.write, ite_true, Option.some.injEq] at stored
    subst returned
    exact ⟨before, after, operands, resultProcess, trace, earlier, reachable, beforeAt, read, runs, actualStep⟩
  obtain ⟨result, actual, generated⟩ := reference_dominating_read (valid := produced) history dominates
    entryDoesNotWrite writerCommits successfulWrite
  cases Option.some.inj (actual.symm.trans seen)
  exact generated

end BeamcProofs.Opt.FullPassSound.Fold
