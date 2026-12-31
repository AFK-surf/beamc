import BeamcProofs.Opt.FullPassSound.Licm.LocalFlow
import BeamcProofs.Opt.FullPassSound.Licm.Forwarding
import BeamcProofs.Opt.FullPassSound.Licm.AppendedReference

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (blockPc slot operand)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

theorem StateAgreement.after_edge {layout : PcLayout} {mask : Nat → Bool}
    {masks : List (Nat → Bool)} {old new oldAfter newAfter : State World}
    (same : StateAgreement layout mask masks (withBudget old 0) (withBudget new 0))
    (dest : Nat)
    (sourceControl : withBudget oldAfter 0 =
      withBudget ((old.withRegs oldAfter.frame.regs).atPc dest) 0)
    (targetControl : withBudget newAfter 0 =
      withBudget ((new.withRegs newAfter.frame.regs).atPc (layout old.currentModule dest)) 0)
    (regs : RegistersAgree mask oldAfter.frame.regs newAfter.frame.regs) :
    StateAgreement layout mask masks oldAfter (withBudget newAfter oldAfter.process.reds) := by
  apply StateAgreement.restore_source_budget
  rw [sourceControl, targetControl]
  exact (same.atPc dest).withRegs regs

/-- Once the chosen source edge and the target preheader have both reached
the header, the original activation and loop cache advance together. -/
theorem RoundActivation.finish_entrance {insertion : LinkedInsertion linked}
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    (orderFits : round.graph.rpo.val.length < 2 ^ 32)
    (nonempty : 0 < round.graph.succs.val.length)
    (graphFits : round.graph.succs.val.length ≤ opt.cfg.NONE.val)
    {old new oldAfter newAfter start finish : State World} {point : SourcePoint round.source}
    {trace : Trace} {writes : List Nat} {masks : List (Nat → Bool)}
    (activation : RoundActivation linked runtime old)
    (selected : activation.start = selectedEntry linked)
    (callers : RoundCallers insertion runtime masks old.stack new.stack)
    (empty : old.frame.handlers = [])
    (step : ssaLocalStep runtime source old = .next trace oldAfter)
    (stack : newAfter.stack = new.stack)
    (pointAt : point.pc linked.edit.referenceBase = oldAfter.frame.point.pc)
    (header : point.row.val = round.header.val) (first : point.column = 0)
    (inside : bmem round.body point.row.val = true)
    (edge : linked.original.cfg.edge old.frame.point.pc oldAfter.frame.point.pc writes)
    (commits : RegisterEffect old.frame.regs oldAfter.frame.regs writes)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt activation.start)
      masks oldAfter (withBudget newAfter oldAfter.process.reds))
    (moduleAt : start.currentModule = round.source.mod_atom.val)
    (evaluated : InsertedEvaluations runtime insertion.bodies start finish)
    (initialValues : ∀ id : ssa.ValId, id.val < round.source.val_types.val.length →
      slot linked.original.entry.params.val id ∉ insertion.bodies.flatMap PrimBlock.replacements →
      old.frame.regs (slot linked.original.entry.params.val id) =
        start.frame.regs (slot linked.original.entry.params.val id))
    (kept : ∀ slot ∈ insertion.bodies.flatMap PrimBlock.replacements,
      newAfter.frame.regs slot = finish.frame.regs slot) :
    PairedRound insertion runtime oldAfter (withBudget newAfter oldAfter.process.reds) := by
  obtain ⟨active, sameEntry⟩ := activation.localStep empty step
  have oldStack := (scopedStep_next.mp step).2.2.1
  refine ⟨active, masks, oldStack ▸ stack.symm ▸ callers, ?_, ?_⟩
  · rwa [sameEntry]
  · intro activeSelected
    obtain ⟨_, _, history⟩ := active.selected_run activeSelected
    obtain ⟨_, _, oldRun⟩ := activation.selected_run selected
    have transfer : LoopTransfer linked.original runtime round.body old oldAfter :=
      ⟨_, point, oldRun.functionRun.inFunction linked.original.closed, edge,
        .step step commits, pointAt, inside⟩
    have registers : RegistersAgree insertion.mask oldAfter.frame.regs newAfter.frame.regs := by
      simpa only [LinkedInsertion.maskAt, selected, ite_true] using
        (show RegistersAgree (insertion.maskAt activation.start) oldAfter.frame.regs newAfter.frame.regs from
          same.frame.registers)
    exact RoundRegisters.at_header rowsFit orderFits nonempty graphFits history transfer
      pointAt header first inside moduleAt evaluated initialValues kept registers

end BeamcProofs.Opt.FullPassSound.Licm
