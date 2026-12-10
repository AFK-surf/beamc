import BeamcProofs.Sim.BeamToSsa.LiftSavedFrameRelocation
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedPassSites
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Spec FullMachine LiftMixed LiftReachableFrames
open BeamcProofs.Opt.Extracted.ProgramSimulation

private def catchSlots (before after : Stage) (i : Nat) : Option Nat :=
  if i = before.savedSlot then some after.savedSlot else retainedSlots (· = 6) i

private theorem mapped_catch_slot {before after : Stage} {i j : Nat}
    (mapped : catchSlots before after i = some j) :
    (i = before.savedSlot ∧ j = after.savedSlot) ∨ (i = 6 ∧ j = 6) := by
  unfold catchSlots retainedSlots at mapped
  split at mapped
  · exact .inl ⟨by assumption, (Option.some.inj mapped).symm⟩
  · split at mapped
    · obtain rfl := Option.some.inj mapped
      exact .inr ⟨by assumption, by assumption⟩
    · cases mapped

def savedLayout (before after : Stage) : Relocation :=
  withLandingSlots
    { points := fun s t => s.modAtom = t.modAtom ∧
        ((s.pc = before.callPc + 1 ∧ t.pc = after.callPc + 1) ∨
          (s.pc = middleCall before + 1 ∧ t.pc = middleCall after + 1) ∨
          (s.pc = before.catchPc ∧ t.pc = after.catchPc))
      slots := fun _ _ => retainedSlots (fun i => i = 4 ∨ i = 6)
      injective := fun _ _ _ _ _ => retainedSlots_injective }
    (fun s t => s.pc = before.catchPc ∧ t.pc = after.catchPc) (fun _ _ => catchSlots before after) (by
      intro _ _ i j k first second
      have separate : after.savedSlot ≠ 6 := by cases after <;> decide
      rcases mapped_catch_slot first with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases mapped_catch_slot second with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)

private theorem return_registers {left right : RegFile}
    (four : left 4 = right 4) (six : left 6 = right 6) :
    Registers (retainedSlots (fun i => i = 4 ∨ i = 6)) left right :=
  retainedSlots_registers (by rintro i (rfl | rfl); exact four; exact six)

private theorem caller_relocation (before after : Stage) (value : FullVal) :
    SavedContinuationRelocation (savedLayout before after) (code before) (code after)
      (targetCaller before value) (targetCaller after value) := by
  apply SavedContinuationRelocation.of_protected (linked_protected_call before) (linked_protected_call after) rfl rfl
  · refine ⟨⟨⟨rfl, .inl ⟨rfl, rfl⟩⟩, ?_, rfl, rfl, rfl, rfl⟩, .cons ?_ .nil, ⟨rfl, rfl⟩⟩
    · cases before <;> cases after <;> exact return_registers rfl rfl
    · cases before <;> cases after <;> rfl
  · refine ⟨⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩, ?_, rfl, rfl⟩
    intro i j mapped
    have kept : catchSlots before after i = some j := by
      simpa [savedLayout, withLandingSlots, Stage.callEdge, LiftSsaExt.ExceptionTarget.handler] using mapped
    rcases mapped_catch_slot kept with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      cases before <;> cases after <;> rfl

private theorem middle_relocation (before after : Stage) :
    SavedContinuationRelocation (savedLayout before after) (code before) (code after)
      (targetMiddle before) (targetMiddle after) :=
  .of_unprotected ⟨⟨⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩,
    (by cases before <;> cases after <;> exact return_registers rfl rfl),
    rfl, rfl, rfl, rfl⟩, .cons (by cases before <;> cases after <;> rfl) .nil, ⟨rfl, rfl⟩⟩

def savedLayouts : Stage → List Relocation
  | .lifted => []
  | .merged => [savedLayout .lifted .merged]
  | .compacted => [savedLayout .merged .compacted, savedLayout .lifted .merged]

theorem saved_relocations (value : FullVal) :
    List.Forall₂ (SavedContinuationRelocation (savedLayout .lifted .merged) (code .lifted) (code .merged))
      [targetMiddle .lifted, targetCaller .lifted value] [targetMiddle .merged, targetCaller .merged value] ∧
    List.Forall₂ (SavedContinuationRelocation (savedLayout .merged .compacted) (code .merged) (code .compacted))
      [targetMiddle .merged, targetCaller .merged value] [targetMiddle .compacted, targetCaller .compacted value] :=
  ⟨.cons (middle_relocation _ _) (.cons (caller_relocation _ _ value) .nil),
    .cons (middle_relocation _ _) (.cons (caller_relocation _ _ value) .nil)⟩

def OriginalSaved (value : FullVal) (s t : Continuation) : Prop :=
  SavedCallProtection s t ∧ (s.frame.handlers ≠ [] → t = targetCaller .lifted value)

theorem lifted_protection (value : FullVal) :
    List.Forall₂ (OriginalSaved value) [sourceMiddle, sourceCaller value]
      [targetMiddle .lifted, targetCaller .lifted value] :=
  .cons ⟨.unprotected rfl rfl rfl rfl, fun guarded => (guarded rfl).elim⟩
    (.cons ⟨.guarded sourceHandler Stage.lifted.callEdge.handler [] rfl rfl rfl rfl rfl, fun _ => rfl⟩ .nil)

/-- The same installed continuations are used by both call pushes and by unwind. -/
theorem frames_at_stage (stage : Stage) (value : FullVal) :
    List.Forall₂ (SavedFramesAcross (OriginalSaved value) (code .lifted) (savedLayouts stage) (code stage))
      [sourceMiddle, sourceCaller value] [targetMiddle stage, targetCaller stage value] := by
  obtain ⟨merge, compact⟩ := saved_relocations value
  have initial := lifted_protection value
  cases stage
  · exact initial.imp (fun _ _ h => .emitted h)
  · exact SavedFramesAcross.relocate_once initial merge
  · exact SavedFramesAcross.relocate_merged_compacted initial merge compact

private theorem catch_slots {before after : Stage} {s t : Frame}
    (moved : LandingAcross (savedLayout before after) s t) (caught : t.point.pc = after.catchPc) :
    s.point.pc = before.catchPc ∧
      (savedLayout before after).slots s.point t.point before.savedSlot = some after.savedSlot ∧
      (savedLayout before after).slots s.point t.point 6 = some 6 := by
  have atCaller : after.catchPc ≠ after.callPc + 1 := by cases after <;> decide
  have atMiddle : after.catchPc ≠ middleCall after + 1 := by cases after <;> decide
  rcases moved.location.2 with ⟨_, wrong⟩ | ⟨_, wrong⟩ | ⟨origin, _⟩
  · exact (atCaller (caught.symm.trans wrong)).elim
  · exact (atMiddle (caught.symm.trans wrong)).elim
  · have distinct : 6 ≠ before.savedSlot := by cases before <;> decide
    exact ⟨origin, by simp [savedLayout, withLandingSlots, origin, caught, catchSlots],
      by simp [savedLayout, withLandingSlots, origin, caught, catchSlots, retainedSlots, distinct]⟩

theorem landing_reads (stage : Stage) (value : FullVal) (extra : Nat) {slots : Nat → Option Nat}
    (chain : LandingChain (ssaCaught .lifted value extra).frame (savedLayouts stage) slots
      (ssaCaught stage value extra).frame) :
    [Stage.lifted.savedSlot, 6].map (ssaCaught .lifted value extra).frame.regs =
      [stage.savedSlot, 6].map (ssaCaught stage value extra).frame.regs := by
  apply chain.reads
  cases stage with
  | lifted => cases chain; exact .cons rfl (.cons rfl .nil)
  | merged =>
    cases chain with
    | relocated prior merged =>
      cases prior
      obtain ⟨_, saved, six⟩ := catch_slots merged rfl
      exact .cons saved (.cons six .nil)
  | compacted =>
    cases chain with
    | relocated prior compacted =>
      cases prior with
      | relocated origin merged =>
        cases origin
        obtain ⟨middlePc, finalSaved, finalSix⟩ := catch_slots compacted rfl
        obtain ⟨_, mergedSaved, mergedSix⟩ := catch_slots merged middlePc
        exact compose_landing_slots (.cons mergedSaved (.cons mergedSix .nil)) (.cons finalSaved (.cons finalSix .nil))

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
