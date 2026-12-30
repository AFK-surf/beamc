import BeamcProofs.Opt.FullPassSound.Licm.RoundSimulation
import BeamcProofs.Opt.FullPassSound.Shared.PassComposition

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (blockPc)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}

/-- The production verifier and the index widths used by the extracted scans. -/
structure HoistRoundDomain (round : HoistRound fi p q fx fx') : Prop where
  checked : ssa.verify.verify_code round.source = ok 0#u8
  instructionsFit : instructionCount round.source.blocks.val < 2 ^ 32
  rowsFit : round.source.blocks.val.length < 2 ^ 32
  orderFits : round.graph.rpo.val.length < 2 ^ 32
  segmentsFit : ∀ graph, ssa.verify.build_segments round.source = ok graph →
    graph.slist.val.length < 2 ^ 32
  graphNonempty : 0 < round.graph.succs.val.length
  graphFits : round.graph.succs.val.length ≤ opt.cfg.NONE.val
  typeFits : round.result.val_types.val.length ≤ 2 ^ 32

/-- Only the actual inserted primitive instructions must succeed without
observable effects, and only at their reachable target states. -/
def HoistRoundSilence (round : HoistRound fi p q fx fx') : Prop :=
  ∀ {source target : Program} {external : Exports}
    {linked : LinkedHoistRound round source target external} (insertion : LinkedInsertion linked),
    ReferenceExternalEntries p external →
    ∀ {World : Type} (runtime : Runtime World), source.RuntimeLinked runtime →
      SilentInsertion runtime target round.result.mod_atom.val insertion.start insertion.bodies

variable {linked : LinkedHoistRound round source target external}

private theorem entry_retained {insertion : LinkedInsertion linked} {runtime : Runtime World}
    {point : Point} {process : Process World} {args : List FullVal}
    (active : RoundActivation linked runtime (State.initial point process args))
    (starts : active.start = point)
    (nonempty : 0 < round.graph.succs.val.length)
    (fits : round.graph.succs.val.length ≤ opt.cfg.NONE.val) :
    ¬ AtMovedInstruction active := by
  rintro ⟨selected, index, position, candidate, pc⟩
  have startPc : point.pc = linked.edit.referenceBase := congrArg Point.pc (starts.symm.trans selected)
  have bounded : index < insertion.bodies.length := insertion.length.symm ▸ (List.getElem?_eq_some_iff.mp candidate).1
  obtain ⟨recorded, found, marked, _, ⟨shape⟩⟩ := insertion.origin (List.getElem?_eq_getElem bounded)
  have equal := Option.some.inj (found.symm.trans candidate)
  subst recorded
  let moved : SourcePoint round.source :=
    ⟨position.1, shape.row, shape.rowAt, position.2.val, (List.getElem?_eq_some_iff.mp shape.operationAt).1.le⟩
  have rowZero : round.source.blocks.val[0]? = some linked.original.entry := by
    simpa only [List.head?_eq_getElem?] using linked.original.entryRead
  let entry : SourcePoint round.source := ⟨0#u32, linked.original.entry, rowZero, 0, Nat.zero_le _⟩
  have entryPc : entry.pc linked.edit.referenceBase = linked.edit.referenceBase := by simp [entry, SourcePoint.pc, blockPc]
  have movedPc : moved.pc linked.edit.referenceBase = linked.edit.referenceBase := pc.symm.trans startPc
  have same := SourcePoint.pc_injective (movedPc.trans entryPc.symm)
  have sameRow : position.1.val = 0 := congrArg (fun (p : SourcePoint round.source) => p.row.val) same
  rw [sameRow, round.entry_outside nonempty fits] at marked
  cases marked

theorem LinkedHoistRound.reference_tables (linked : LinkedHoistRound round source target external)
    (domain : HoistRoundDomain round) :
    let layout := roundLayout linked.edit round.candidates.val
    target.exports = layout.exports source.exports ∧
      target.funs = layout.closures source.funs ∧ target.atomTable = source.atomTable :=
  linked.edit.reference_tables linked.relocates (linked.linked_closures domain.instructionsFit domain.rowsFit)
    linked.lowerSource linked.lowerTarget

private theorem export_is_reference_entry (linked : LinkedHoistRound round source target external)
    (allowed : ReferenceExternalEntries p external) (call : ExportedCall)
    {point : Point} (entry : call.entry source = some point) :
    ReferenceEntry p point := by
  unfold ExportedCall.entry at entry
  split at entry
  · split at entry
    · rename_i pc found
      cases Option.some.inj entry
      exact linked_reference_function_entry linked.lowerSource allowed found
    · cases entry
  · cases entry

private theorem roundObserved_initial {insertion : LinkedInsertion linked} {runtime : Runtime World}
    (rows : LinkedRetainedRows linked) (domain : HoistRoundDomain round) (conditions : RoundConditions insertion runtime)
    (call : ExportedCall) (process : Process World) {original optimized : Point}
    (valid : call.ValidFor source) (sourceAt : call.entry source = some original)
    (targetAt : call.entry target = some optimized) :
    (roundObservedSimulation rows conditions).related
      (withBudget (State.initial optimized process call.args) 0)
      (withBudget (State.initial original process call.args) 0) := by
  have follows := (roundLayout linked.edit round.candidates.val).exportedCall_entry call
    (linked.reference_tables domain).1
  rw [sourceAt, targetAt] at follows
  have pc := Option.some.inj follows
  subst optimized
  let old := State.initial original process call.args
  let new := State.initial ((roundLayout linked.edit round.candidates.val).point original) process call.args
  obtain ⟨active, starts⟩ := RoundActivation.initial (linked := linked) (runtime := runtime) original
    (export_is_reference_entry linked conditions.externalEntries call sourceAt) process call.args []
  have same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      [] old (withBudget new old.process.reds) := by
    have budget : withBudget new old.process.reds = new := withBudget_same new
    rw [budget]
    exact ⟨⟨rfl, RegistersAgree.refl _ _⟩, .nil, rfl⟩
  have facts : active.registers insertion new.frame.regs :=
    active.entry_registers conditions.graphNonempty conditions.graphFits starts
  have kept := entry_retained (insertion := insertion) active starts conditions.graphNonempty conditions.graphFits
  have validTarget : call.ValidFor target := by
    have signatures := (linked.reference_tables domain).2.1
    simpa only [ExportedCall.ValidFor, signatures, PcLayout.closure_signatures] using valid
  obtain ⟨n, finish, bound, path, ready⟩ := ready_after_prefix (new := new) rows conditions active .nil same facts kept
    (.entry call process original valid sourceAt) (.entry call process _ validTarget targetAt)
  exact ⟨n, finish, bound.trans (by unfold roundPrefixBound; omega), path, ready⟩

noncomputable def roundMachineSimulation {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) {runtime : Runtime World} (conditions : RoundConditions insertion runtime) :
    StutteringSimulation (FullSsa.step runtime target) (FullSsa.step runtime source) :=
  let upstream := realize_observed linked.lowerSource runtime
  let observed := roundObservedSimulation rows conditions
  let downstream := observe_actual linked.lowerTarget runtime
  (upstream.thenBounded observed (roundPrefixBound insertion) (roundObservedSimulation_bounded rows conditions))
    |>.thenBounded downstream 0 (fun _ _ => Nat.zero_le 0)

theorem roundMachineSimulation_bounded {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) {runtime : Runtime World} (conditions : RoundConditions insertion runtime)
    (t s : State World) :
    (roundMachineSimulation rows conditions).rank t s ≤ roundPrefixBound insertion := by
  let upstream := realize_observed linked.lowerSource runtime
  let observed := roundObservedSimulation rows conditions
  let downstream := observe_actual linked.lowerTarget runtime
  let first := upstream.thenBounded observed (roundPrefixBound insertion) (roundObservedSimulation_bounded rows conditions)
  have firstBound : ∀ middle start, first.rank middle start ≤ roundPrefixBound insertion := by
    intro middle start
    simpa only [Nat.zero_mul, Nat.zero_add] using
      upstream.thenBounded_rank_bound observed 0 (roundPrefixBound insertion) (fun _ _ => Nat.zero_le 0)
        (roundObservedSimulation_bounded rows conditions) middle start
  change (first.thenBounded downstream 0 (fun _ _ => Nat.zero_le 0)).rank t s ≤ _
  simpa only [Nat.zero_add, Nat.mul_one, Nat.add_zero] using
    first.thenBounded_rank_bound downstream (roundPrefixBound insertion) 0 firstBound
      (fun _ _ => Nat.zero_le 0) t s

theorem roundMachineSimulation_initial {insertion : LinkedInsertion linked} {runtime : Runtime World}
    (rows : LinkedRetainedRows linked) (domain : HoistRoundDomain round) (conditions : RoundConditions insertion runtime)
    (call : ExportedCall) (process : Process World) {original optimized : Point}
    (valid : call.ValidFor source) (sourceAt : call.entry source = some original)
    (targetAt : call.entry target = some optimized) :
    (roundMachineSimulation rows conditions).related
      (State.initial optimized process call.args) (State.initial original process call.args) :=
  ⟨_, rfl, _, roundObserved_initial rows domain conditions call process valid sourceAt targetAt, rfl⟩

end BeamcProofs.Opt.FullPassSound.Licm
