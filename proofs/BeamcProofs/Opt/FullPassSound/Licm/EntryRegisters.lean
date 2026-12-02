import BeamcProofs.Opt.FullPassSound.Licm.RoundRelation
import BeamcProofs.Opt.FullPassSound.Licm.SlotDisjoint

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (slot blockPc)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

theorem reference_run_cfg_path {cfg : FunctionCfg} {program : Program}
    {initial : Process World} {args : List FullVal} {saved : List Continuation} {state : State World}
    (history : ReferenceRun cfg runtime program initial args saved state) :
    Relation.ReflTransGen (CfgSuccessor cfg) cfg.entry state.frame.point.pc := by
  induction history with
  | entry => exact .refl
  | take _ _ edge ih => exact ih.tail ⟨_, edge⟩

/-- On either production preheader path, executing the actual hoists and
forwarding the unchanged arguments installs a valid loop-entry cache. -/
theorem RoundRegisters.at_header {insertion : LinkedInsertion linked}
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    (orderFits : round.graph.rpo.val.length < 2 ^ 32)
    (nonempty : 0 < round.graph.succs.val.length)
    (graphFits : round.graph.succs.val.length ≤ opt.cfg.NONE.val)
    {before after start finish : State World} {saved : List Continuation}
    {initial : Process World} {args : List FullVal} {point : SourcePoint round.source}
    {targetRegs : RegFile}
    (history : ReferenceRun linked.original.cfg runtime source initial args saved after)
    (sourceStep : LoopTransfer linked.original runtime round.body before after)
    (afterPc : point.pc linked.edit.referenceBase = after.frame.point.pc)
    (atHeader : point.row.val = round.header.val) (atEntry : point.column = 0)
    (within : bmem round.body point.row.val = true)
    (startModule : start.currentModule = round.source.mod_atom.val)
    (evaluated : InsertedEvaluations runtime insertion.bodies start finish)
    (initialValues : ∀ id : ssa.ValId, id.val < round.source.val_types.val.length →
      slot linked.original.entry.params.val id ∉ insertion.bodies.flatMap PrimBlock.replacements →
      before.frame.regs (slot linked.original.entry.params.val id) =
        start.frame.regs (slot linked.original.entry.params.val id))
    (kept : ∀ physical ∈ insertion.bodies.flatMap PrimBlock.replacements,
      targetRegs physical = finish.frame.regs physical)
    (unchanged : RegistersAgree insertion.mask after.frame.regs targetRegs) :
    RoundRegisters insertion runtime after targetRegs := by
  have path : Relation.ReflTransGen (CfgSuccessor linked.original.cfg) linked.edit.referenceBase
      (point.pc linked.edit.referenceBase) := by
    rw [afterPc]
    exact reference_run_cfg_path history
  have headerPc : after.frame.point.pc = blockPc round.source linked.edit.referenceBase round.header.val := by
    rw [← afterPc, SourcePoint.pc, atHeader, atEntry, Nat.add_zero]
  refine ⟨?_, fun _ _ _ => ?_⟩
  · rw [headerPc]
    exact insertion.pending_at_header rowsFit orderFits nonempty graphFits path within
      (fun id bounded unmoved => (unchanged _ (insertion.typed_slot_kept bounded unmoved)).symm)
  · exact ⟨before, start, finish, startModule, evaluated, Relation.ReflTransGen.single sourceStep,
      initialValues, kept⟩

end BeamcProofs.Opt.FullPassSound.Licm
