import BeamcProofs.Opt.Extracted.ClosedCodeRegion
import BeamcProofs.Opt.Extracted.RelocatedCodeRows

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted

open Spec FullMachine FullSsa FullPassSound

/-- First check the rows and table entries used by the invocation in source
coordinates. Then check that those rows have the target coordinates and that
the target tables name the relocated entries. The intermediate program lets
unreachable rows and unused table entries change without extending the region. -/
structure RelocatedCodeRegion (source target : Program) where
  reference : Program
  closed : ClosedCodeRegion source reference
  layout : PcLayout
  rows : ∀ point, closed.inside point →
    (target.blocks point.modAtom)[layout point.modAtom point.pc]? =
      ((reference.blocks point.modAtom)[point.pc]?).map (rewriteBlock (layout point.modAtom) id)
  layout_checked : ∀ point, closed.inside point → ∀ row,
    (reference.blocks point.modAtom)[point.pc]? = some row →
      RelocatedCodeRegion.RowLayout layout point row
  exports : target.exports = layout.exports reference.exports
  funs : target.funs = layout.closures reference.funs

namespace RelocatedCodeRegion

def Starts {World : Type} {source target : Program} (region : RelocatedCodeRegion source target)
    (state : State World) : Prop :=
  region.closed.Starts state

/-- The original same-address certificate is a relocation through the
identity map, with the target also serving as the reference program. -/
def of_closed {source target : Program} (region : ClosedCodeRegion source target) :
    RelocatedCodeRegion source target where
  reference := target
  closed := region
  layout := fun _ => id
  rows := by
    intro point _
    change (target.blocks point.modAtom)[point.pc]? =
      ((target.blocks point.modAtom)[point.pc]?).map (rewriteBlock id id)
    cases (target.blocks point.modAtom)[point.pc]? with
    | none => rfl
    | some row => simp only [Option.map_some, rewriteBlock_identity]
  layout_checked := by
    intro point _ row _
    exact ⟨fun _ => rfl, fun _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
  exports := by
    funext m n arity
    unfold PcLayout.exports
    cases target.exports m n arity <;> rfl
  funs := by
    funext m index
    unfold PcLayout.closures
    cases target.funs m index <;> rfl

theorem of_closed_state {World : Type} {source target : Program}
    (region : ClosedCodeRegion source target) (state : State World) :
    (of_closed region).layout.state state = state := by
  let layout : PcLayout := fun _ => id
  change layout.state state = state
  have handler (m : Nat) (entry : Handler) : layout.handler m entry = entry := by
    cases entry
    rfl
  have frame (entry : Frame) : layout.frame entry = entry := by
    rcases entry with ⟨⟨m, pc⟩, registers, handlers, caught⟩
    have sameHandlers : handlers.map (layout.handler m) = handlers := by
      have same : layout.handler m = id := funext (handler m)
      rw [same, List.map_id]
    cases caught with
    | none => simp only [PcLayout.frame, PcLayout.point, layout, id_eq, sameHandlers, Option.map_none]
    | some info =>
      obtain ⟨entry, exception⟩ := info
      simp only [PcLayout.frame, PcLayout.point, layout, id_eq, sameHandlers, Option.map_some, handler]
  have continuation (entry : Continuation) : layout.continuation entry = entry := by
    rcases entry with ⟨saved, dst, workers, edge⟩
    cases edge <;> simp [PcLayout.continuation, frame, handler]
  have same : layout.continuation = id := funext continuation
  simp only [PcLayout.state, frame, same, List.map_id]

/-- Removing unchecked rows with the compactor supplies the layout checks
directly. No proof about an executable transition enters the certificate. -/
def of_compaction {source reference : Program} (region : ClosedCodeRegion source reference)
    (keep : Nat → Nat → Bool)
    (retained : ∀ point, region.inside point → keep point.modAtom point.pc = true) :
    RelocatedCodeRegion source (Compaction.apply keep (fun _ _ => id) reference) where
  reference := reference
  closed := region
  layout := fun m => Compaction.position (keep m)
  rows := by
    intro point inside
    exact Compaction.apply_lookup keep _ reference point.modAtom point.pc (retained point inside)
  layout_checked := by
    intro point inside row fetched
    have kept := retained point inside
    refine ⟨fun _ => by simp only [Compaction.position_next, kept, ite_true],
      fun dest _ => Compaction.jump_direction (keep point.modAtom) point.pc dest kept, ?_⟩
    intro body same waits dest
    subst same
    have closed := region.closed point inside (.ext body) ((region.agree point inside).trans fetched)
    have nextInside : region.inside ⟨point.modAtom, point.pc + 1⟩ := by
      cases body <;> simp only [ExtBlock.waits] at waits
      · exact closed.1
      · exact closed.1
    exact Compaction.jump_direction (keep point.modAtom) (point.pc + 1) dest
      (retained _ nextInside)
  exports := rfl
  funs := rfl

/-- Exactly the same trace is emitted in one step, including yields and
blocking. The source successor remains eligible for the same check. -/
theorem step_eq_and_stays {World : Type} (runtime : Runtime World)
    {source target : Program} (region : RelocatedCodeRegion source target)
    (atoms : runtime.atomNames = source.atomTable)
    {start : State World} (started : region.Starts start) :
    step runtime target (region.layout.state start) =
        region.layout.result (step runtime source start) ∧
      ClosedCodeRegion.Stays region.closed.inside (step runtime source start) := by
  obtain ⟨same, stays⟩ := region.closed.step_eq_and_stays runtime atoms started
  refine ⟨?_, stays⟩
  rw [same]
  have inside := started.frame.point
  have mapped := region.rows start.frame.point inside
  let destination := region.layout start.frame.point.modAtom start.frame.point.pc
  change (match (target.blocks start.frame.point.modAtom)[destination]? with
      | none => .stuck
      | some row => exec runtime target (region.layout.state start) row) =
    region.layout.result (step runtime region.reference start)
  rw [mapped]
  unfold step State.currentModule
  cases fetched : (region.reference.blocks start.frame.point.modAtom)[start.frame.point.pc]? with
  | none => rfl
  | some row =>
    exact exec_relocated region.layout runtime region.reference target start row
      region.exports region.funs (region.layout_checked start.frame.point inside row fetched)

theorem run_relocated {World : Type} {runtime : Runtime World}
    {source target : Program} (region : RelocatedCodeRegion source target)
    (atoms : runtime.atomNames = source.atomTable)
    {start : State World} (started : region.Starts start) (fuel : Nat) :
    let original := TracedStep.run (step runtime source) fuel start
    TracedStep.run (step runtime target) fuel (region.layout.state start) =
      (original.1, original.2.map (Sum.map id region.layout.state)) := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨same, stays⟩ := region.step_eq_and_stays runtime atoms started
    simp only [TracedStep.run, same]
    cases next : step runtime source start with
    | next trace state =>
      rw [next] at stays
      have later := ih stays
      dsimp only [PcLayout.result]
      rw [later]
    | _ => rfl

theorem run_done_iff {World : Type} {runtime : Runtime World}
    {source target : Program} (region : RelocatedCodeRegion source target)
    (atoms : runtime.atomNames = source.atomTable)
    {start : State World} (started : region.Starts start) (fuel : Nat) (trace : Trace) (final : Final) :
    TracedStep.run (step runtime target) fuel (region.layout.state start) = (trace, some (.inl final)) ↔
      TracedStep.run (step runtime source) fuel start = (trace, some (.inl final)) := by
  rw [region.run_relocated atoms started fuel]
  cases TracedStep.run (step runtime source) fuel start with
  | mk events result =>
    cases result with
    | none => simp
    | some outcome => cases outcome <;> simp [Sum.map]

theorem refines {World : Type} {runtime : Runtime World}
    {source target : Program} (region : RelocatedCodeRegion source target)
    (atoms : runtime.atomNames = source.atomTable)
    {start : State World} (started : region.Starts start) :
    ForwardRewrite.Refines runtime source target start (region.layout.state start) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨events, ⟨fuel, ran⟩, visible⟩
    have same := congrArg Prod.fst (region.run_relocated (runtime := runtime) atoms started fuel)
    exact ⟨events, ⟨fuel, same.symm.trans ran⟩, visible⟩
  · intro fuel trace final ran
    exact ⟨fuel, trace, (region.run_done_iff atoms started fuel trace final).mp ran, rfl⟩

end RelocatedCodeRegion
end BeamcProofs.Opt.Extracted
