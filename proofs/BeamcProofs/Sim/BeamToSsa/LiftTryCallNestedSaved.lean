import BeamcProofs.Sim.BeamToSsa.LiftSavedFrameRelocation
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSsa
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Spec FullMachine LiftMixed LiftReachableFrames
open BeamcProofs.Opt.Extracted.ProgramSimulation

private def savedSlotMap (before after : Stage) (slot : Nat) : Option Nat :=
  if slot = before.savedSlot then some after.savedSlot
  else if slot = 4 ∨ slot = 6 then some slot else none

private theorem mapped_slot {before after : Stage} {left right : Nat}
    (mapped : savedSlotMap before after left = some right) :
    (left = before.savedSlot ∧ right = after.savedSlot) ∨ (left = right ∧ (right = 4 ∨ right = 6)) := by
  unfold savedSlotMap at mapped
  split at mapped
  · exact .inl ⟨by assumption, (Option.some.inj mapped).symm⟩
  · split at mapped
    · obtain rfl := Option.some.inj mapped
      exact .inr ⟨rfl, by assumption⟩
    · cases mapped

private def savedLayout (before after : Stage) : Relocation where
  points s t := s.modAtom = t.modAtom ∧
    ((s.pc = before.callPc + 1 ∧ t.pc = after.callPc + 1) ∨
      (s.pc = middleCall before + 1 ∧ t.pc = middleCall after + 1) ∨
      (s.pc = before.catchPc ∧ t.pc = after.catchPc))
  slots _ _ := savedSlotMap before after
  injective := by
    intro _ _ _ _ _ left right
    have bound : after.savedSlot < 4 := by cases after <;> decide
    rcases mapped_slot left with ⟨_, _⟩ | ⟨_, h₁ | h₁⟩ <;>
      rcases mapped_slot right with ⟨_, _⟩ | ⟨_, h₂ | h₂⟩ <;> omega

private theorem saved_registers {before after : Stage} {left right : RegFile}
    (saved : left before.savedSlot = right after.savedSlot)
    (four : left 4 = right 4) (six : left 6 = right 6) : Registers (savedSlotMap before after) left right := by
  intro a b map
  rcases mapped_slot map with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact saved
  · exact four
  · exact six

private theorem caller_relocation (before after : Stage) (value : FullVal) :
    SavedContinuationRelocation (savedLayout before after) (code before) (code after)
      (targetCaller before value) (targetCaller after value) := by
  apply SavedContinuationRelocation.of_protected (protected_call before) (protected_call after) rfl rfl
  · refine ⟨⟨⟨rfl, .inl ⟨rfl, rfl⟩⟩, saved_registers ?_ ?_ ?_, rfl, rfl, rfl, rfl⟩, .cons ?_ .nil⟩
    all_goals cases before <;> cases after <;> rfl
  · exact ⟨⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩, rfl, rfl⟩

private theorem middle_relocation (before after : Stage) :
    SavedContinuationRelocation (savedLayout before after) (code before) (code after)
      (targetMiddle before) (targetMiddle after) :=
  .of_unprotected ⟨⟨⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩,
    saved_registers (by cases before <;> cases after <;> rfl) (by cases before <;> cases after <;> rfl)
      (by cases before <;> cases after <;> rfl),
    rfl, rfl, rfl, rfl⟩, .cons (by cases before <;> cases after <;> rfl) .nil⟩

theorem saved_relocations (value : FullVal) : ∃ merged compacted : Relocation,
    List.Forall₂ (SavedContinuationRelocation merged (code .lifted) (code .merged))
      [targetMiddle .lifted, targetCaller .lifted value] [targetMiddle .merged, targetCaller .merged value] ∧
    List.Forall₂ (SavedContinuationRelocation compacted (code .merged) (code .compacted))
      [targetMiddle .merged, targetCaller .merged value] [targetMiddle .compacted, targetCaller .compacted value] :=
  ⟨savedLayout .lifted .merged, savedLayout .merged .compacted,
    .cons (middle_relocation _ _) (.cons (caller_relocation _ _ value) .nil),
    .cons (middle_relocation _ _) (.cons (caller_relocation _ _ value) .nil)⟩

theorem saved_protection (stage : Stage) (value : FullVal) :
    List.Forall₂ SavedCallProtection [sourceMiddle, sourceCaller value]
      [targetMiddle stage, targetCaller stage value] := by
  have middle : SavedCallProtection sourceMiddle (targetMiddle .lifted) := .unprotected rfl rfl
  have caller : SavedCallProtection (sourceCaller value) (targetCaller .lifted value) :=
    .guarded sourceHandler (Stage.lifted.callEdge.handler) [] rfl rfl rfl
  have mergedMiddle := (middle_relocation .lifted .merged).protection middle
  have mergedCaller := (caller_relocation .lifted .merged value).protection caller
  cases stage
  · exact .cons middle (.cons caller .nil)
  · exact .cons mergedMiddle (.cons mergedCaller .nil)
  · exact .cons ((middle_relocation .merged .compacted).protection mergedMiddle)
      (.cons ((caller_relocation .merged .compacted value).protection mergedCaller) .nil)

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
