import BeamcProofs.Opt.FullPassSound.Licm.LoopTransition
import BeamcProofs.Opt.FullPassSound.Licm.ReusedPreheader

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Ssa (cast_usize)
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (blockPc operand slot edge term)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

/-- The actual reused preheader jumps with the same arguments after its
inserted instructions. Either both machines jump, or both lack an operand. -/
theorem ReusedPreheader.advance {insertion : LinkedInsertion linked} (reused : ReusedPreheader round)
    (rows : LinkedRetainedRows linked)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments round.source = ok graph → graph.slist.val.length < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    (orderFits : round.graph.rpo.val.length < 2 ^ 32)
    (nonempty : 0 < round.graph.succs.val.length)
    (graphFits : round.graph.succs.val.length ≤ opt.cfg.NONE.val)
    {old first inserted : State World} {masks : List (Nat → Bool)}
    (active : RoundActivation linked runtime old) (selected : active.start = selectedEntry linked)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks old (withBudget first old.process.reds))
    (callers : RoundCallers insertion runtime masks old.stack first.stack)
    (facts : active.registers insertion first.frame.regs)
    (empty : old.frame.handlers = [])
    (atTerm : old.frame.point.pc =
      blockPc round.source linked.edit.referenceBase round.preheader.val + reused.original.instrs.val.length)
    (evaluated : InsertedEvaluations runtime insertion.bodies first inserted)
    (preserves : ∀ physical, physical ∉ insertion.bodies.flatMap PrimBlock.replacements →
      inserted.frame.regs physical = first.frame.regs physical)
    (control : inserted = (first.withRegs inserted.frame.regs).atPc (insertion.start + insertion.bodies.length)) :
    (FullSsa.step runtime source old = .stuck ∧ FullSsa.step runtime target inserted = .stuck) ∨
    ∃ oldTrace targetTrace oldAfter targetAfter,
      FullSsa.step runtime source old = .next oldTrace oldAfter ∧
      FullSsa.step runtime target inserted = .next targetTrace targetAfter ∧
      eraseInternalEvents oldTrace = [] ∧ eraseInternalEvents targetTrace = [] ∧
      PairedRound insertion runtime oldAfter (withBudget targetAfter oldAfter.process.reds) := by
  obtain ⟨initial, args, history⟩ := active.selected_run selected
  have oldModule : old.currentModule = round.source.mod_atom.val := history.functionRun.inModule
  have startModule : first.currentModule = round.source.mod_atom.val := same.moduleAtom.trans oldModule
  have insertModule : inserted.currentModule = round.result.mod_atom.val := by
    rw [control]
    change first.currentModule = round.result.mod_atom.val
    exact startModule.trans (congrArg UScalar.val linked.linkCode.moduleAtom).symm
  have insertPc : inserted.frame.point.pc = insertion.start + insertion.bodies.length := by rw [control]; rfl
  obtain ⟨head, header, arguments, jump, isHead, atHead, shape, oldCode, lowered, toHead⟩ :=
    reused.source_jump linked.original
  have selectedEdge : edge round.source linked.edit.referenceBase linked.original.entry.params.val head
      arguments.val = some jump := by
    have fromTerm := lowered
    rw [shape] at fromTerm
    simp only [term] at fromTerm
    cases actual : edge round.source linked.edit.referenceBase
        linked.original.entry.params.val head arguments.val with
    | none => rw [actual] at fromTerm; cases fromTerm
    | some exit =>
      rw [actual] at fromTerm
      have eq := Option.some.inj fromTerm
      cases eq
      rfl
  obtain ⟨originalHead, found, width, bindings⟩ := reference_edge_exists selectedEdge
  have headEq := Option.some.inj (found.symm.trans atHead)
  subst originalHead
  let params := header.params.val.map (slot linked.original.entry.params.val)
  let operands := arguments.val.map (operand linked.original.entry.params.val)
  let oldHeader := blockPc round.source linked.edit.referenceBase round.header.val
  let newHeader := blockPc round.result linked.edit.referenceBase round.header.val
  have jumpEq : jump = ⟨oldHeader, params.zip operands⟩ := by
    rw [bindings, isHead]
  obtain ⟨argsAt, original, targetAt⟩ := reused.paired_jump insertion rows
  rw [original] at oldCode
  have sameArgs : argsAt = params.zip operands := by
    rw [jumpEq] at oldCode
    cases Option.some.inj oldCode
    rfl
  subst argsAt
  let oldEdge : Edge := ⟨oldHeader, params.zip operands⟩
  let newEdge : Edge := ⟨newHeader, params.zip operands⟩
  have sourceAt : (source.blocks old.currentModule)[old.frame.point.pc]? =
      some (.control (.condBr (.constant (.bool true)) oldEdge oldEdge)) := by
    rwa [oldModule, atTerm]
  have codeAt : (target.blocks inserted.currentModule)[inserted.frame.point.pc]? =
      some (.control (.condBr (.constant (.bool true)) newEdge newEdge)) := by
    rwa [insertModule, insertPc]
  have lowers : term round.source linked.edit.referenceBase linked.original.entry.params.val
      linked.original.resolve reused.original.term linked.original.link =
        some (.condBr (.constant (.bool true)) oldEdge oldEdge) := by rwa [jumpEq] at lowered
  have widthSlots : params.length = operands.length := by simpa only [params, operands, List.length_map] using width
  have argsPath := reference_run_cfg_path history
  rw [atTerm] at argsPath
  have reads : ∀ arg ∈ operands, arg.read inserted.frame.regs = arg.read old.frame.regs := by
    intro arg seen
    have inBindings : arg ∈ (params.zip operands).map Prod.snd := by
      rwa [List.map_snd_zip (Nat.le_of_eq widthSlots.symm)]
    have appears : arg ∈ controlOperands (.condBr (.constant (.bool true)) oldEdge oldEdge) := by
      simp [controlOperands, oldEdge, inBindings]
    have prior := (facts selected).pending
    rw [atTerm] at prior
    have equal := prior.terminator_read checked fits edgesFit reused.atBlock lowers appears
    apply Eq.trans _ equal
    cases arg with
    | constant => rfl
    | param index =>
      cases index with
      | zero => rfl
      | succ physical =>
        exact preserves physical
          (reused.jump_operand_unmoved insertion checked fits edgesFit rowsFit orderFits nonempty graphFits
            argsPath lowers appears (by simp [operandSlots]))
  have originalStep : FullSsa.step runtime source old = execEdge runtime old oldEdge := by
    rw [FullSsa.step, sourceAt]
    rfl
  have targetStep : FullSsa.step runtime target inserted = execEdge runtime inserted newEdge := by
    rw [FullSsa.step, codeAt]
    rfl
  rcases corresponding_branch runtime (sourcePc := oldHeader) (targetPc := newHeader) widthSlots widthSlots reads with
    ⟨_, stopped, stoppedTarget⟩ | ⟨values, trace, updatedTrace, oldAfter, newAfter, oldRegs, newRegs,
        _, _, committed, committedTarget, moves, movesTarget, visible, visibleTarget, oldFrame, _, oldStack,
        newStack, oldControl, newControl⟩
  · exact .inl ⟨originalStep.trans stopped, targetStep.trans stoppedTarget⟩
  · have sourceExec : FullSsa.step runtime source old = .next trace oldAfter := originalStep.trans moves
    have takes : ssaLocalStep runtime source old = .next trace oldAfter := by
      apply scopedStep_next.mpr
      refine ⟨sourceExec, ?_, oldStack.symm, ?_⟩
      · simp [ssaLocalPoint, sourceAt, ssaLocalBlock, Spec.FullSsa.Block.isLocal]
      · exact (congrArg (fun f : Frame => f.point.modAtom) oldFrame).symm
    have matched : RegistersAgree (insertion.maskAt active.start) old.frame.regs inserted.frame.regs := by
      intro physical visible
      have outside : physical ∉ insertion.bodies.flatMap PrimBlock.replacements := by
        intro present
        simp [LinkedInsertion.maskAt, selected, LinkedInsertion.mask, present] at visible
      rw [preserves physical outside]
      exact same.frame.registers physical visible
    obtain ⟨regs, written, agrees⟩ := matched.writeMany committed
    rw [committedTarget] at written
    have sameRegs := Option.some.inj written
    subst regs
    have sourceRegs : oldAfter.frame.regs = oldRegs := congrArg Frame.regs oldFrame
    have targetRegs := congrArg Frame.regs ((execEdge_control runtime inserted newEdge movesTarget).2 ▸ rfl :
      (withBudget newAfter 0).frame = (withBudget newAfter 0).frame)
    have targetRegs : newAfter.frame.regs = newRegs := by
      have normalized := congrArg (fun state : State World => state.frame.regs) newControl
      exact normalized
    have mapped := rows.address atHead (col := 0) (Nat.zero_le _)
    simp only [retainedColumn, Compaction.position, Nat.add_zero, isHead] at mapped
    have afterState : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
        masks oldAfter (withBudget newAfter oldAfter.process.reds) := by
      apply StateAgreement.after_edge (stateAgreement_withBudget same 0) oldHeader
      · rw [sourceRegs]
        exact oldControl
      · rw [oldModule]
        rw [show roundLayout linked.edit round.candidates.val round.source.mod_atom.val oldHeader = newHeader from mapped]
        rw [targetRegs, newControl, control]
        rfl
      · rw [sourceRegs, targetRegs]
        exact agrees
    let position : SourcePoint round.source := ⟨head, header, atHead, 0, Nat.zero_le _⟩
    have atPosition : position.pc linked.edit.referenceBase = oldAfter.frame.point.pc := by
      have address := congrArg (fun f : Frame => f.point.pc) oldFrame
      change oldAfter.frame.point.pc = oldHeader at address
      simpa only [position, SourcePoint.pc, Nat.add_zero, isHead] using address.symm
    have sourceEdge : linked.original.cfg.edge old.frame.point.pc oldAfter.frame.point.pc params := by
      have address := congrArg (fun f : Frame => f.point.pc) oldFrame
      change oldAfter.frame.point.pc = oldHeader at address
      change (oldAfter.frame.point.pc, params) ∈
        (match (source.blocks round.source.mod_atom.val)[old.frame.point.pc]? with
         | none => []
         | some (.prim body) => primitiveSuccessors old.frame.point.pc [] body
         | some (.control control) => controlSuccessors old.frame.point.pc [] control
         | some (.ext body) => extSuccessors old.frame.point.pc [] body)
      rw [atTerm, original, address]
      have names : (params.zip operands).map Prod.fst = params := by
        exact List.map_fst_zip (Nat.le_of_eq widthSlots)
      simp [controlSuccessors, oldHeader, names]
    have noWrite : ∀ physical ∈ insertion.bodies.flatMap PrimBlock.replacements, physical ∉ params := by
      intro physical moved written
      have inside := history.functionRun.inFunction linked.original.closed
      obtain ⟨_, reads, present⟩ := linked.original.write_site inside sourceEdge written
      obtain ⟨body, found, slotIn⟩ := List.mem_flatMap.mp moved
      obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp found
      obtain ⟨candidate, _, _, _, ⟨chosen⟩⟩ := insertion.origin atIndex
      have matchSlot : physical = chosen.physical := by
        simpa only [chosen.replaced, List.mem_singleton] using slotIn
      have sameId := Extracted.CoreToFullSsa.slot_injective _
        (reads.symm.trans (matchSlot.trans chosen.slotAt))
      obtain ⟨writtenAt, _, column, site⟩ := chosen.writePoint
      have equal := present.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify checked) fits) (sameId.symm ▸ site)
      have samePoint := SourcePoint.pc_injective (atPosition.trans equal)
      have zero := congrArg SourcePoint.column samePoint
      change 0 = writtenAt.column at zero
      omega
    have finalStack : newAfter.stack = first.stack := by
      rw [newStack, control]
      rfl
    refine .inr ⟨trace, updatedTrace, oldAfter, newAfter, sourceExec, targetStep.trans movesTarget,
      visible, visibleTarget, ?_⟩
    apply active.finish_entrance rowsFit orderFits nonempty graphFits selected callers empty
      takes finalStack atPosition isHead rfl (isHead.symm ▸ round.closedBody.headerMarked) sourceEdge
      (RegisterEffect.writeMany (sourceRegs.symm ▸ committed)) afterState startModule evaluated ?_ ?_
    · intro id bounded unmoved
      have mask : insertion.mask (slot linked.original.entry.params.val id) = false :=
        insertion.typed_slot_kept bounded unmoved
      exact same.frame.registers _ (by simpa only [LinkedInsertion.maskAt, selected, ite_true] using mask)
    · intro physical moved
      exact (RegisterEffect.writeMany (targetRegs.symm ▸ committedTarget)).unchanged _ (noWrite _ moved)

end BeamcProofs.Opt.FullPassSound.Licm
