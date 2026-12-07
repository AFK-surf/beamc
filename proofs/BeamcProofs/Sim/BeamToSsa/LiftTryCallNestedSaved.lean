import BeamcProofs.Sim.BeamToSsa.LiftSavedFrameRelocation
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedPassSites
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSource

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Spec FullMachine LiftMixed LiftReachableFrames
open BeamcProofs.Opt.Extracted.ProgramSimulation

private def savedLayout (before after : Stage) : Relocation :=
  withLandingSlot
    { points := fun s t => s.modAtom = t.modAtom ∧
        ((s.pc = before.callPc + 1 ∧ t.pc = after.callPc + 1) ∨
          (s.pc = middleCall before + 1 ∧ t.pc = middleCall after + 1) ∨
          (s.pc = before.catchPc ∧ t.pc = after.catchPc))
      slots := fun _ _ => retainedSlots (fun i => i = 4 ∨ i = 6)
      injective := fun _ _ _ _ _ => retainedSlots_injective }
    (fun s t => s.pc = before.catchPc ∧ t.pc = after.catchPc) before.savedSlot after.savedSlot

private theorem return_registers {left right : RegFile}
    (four : left 4 = right 4) (six : left 6 = right 6) :
    Registers (retainedSlots (fun i => i = 4 ∨ i = 6)) left right :=
  retainedSlots_registers (by rintro i (rfl | rfl); exact four; exact six)

private theorem caller_relocation (before after : Stage) (value : FullVal) :
    SavedContinuationRelocation (savedLayout before after) (code before) (code after)
      (targetCaller before value) (targetCaller after value) := by
  apply SavedContinuationRelocation.of_protected (linked_protected_call before) (linked_protected_call after) rfl rfl
  · refine ⟨⟨⟨rfl, .inl ⟨rfl, rfl⟩⟩, ?_, rfl, rfl, rfl, rfl⟩, .cons ?_ .nil⟩
    · cases before <;> cases after <;> exact return_registers rfl rfl
    · cases before <;> cases after <;> rfl
  · refine ⟨⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩, ?_, rfl, rfl⟩
    cases before <;> cases after <;> exact landingSlot_registers rfl

private theorem middle_relocation (before after : Stage) :
    SavedContinuationRelocation (savedLayout before after) (code before) (code after)
      (targetMiddle before) (targetMiddle after) :=
  .of_unprotected ⟨⟨⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩,
    (by cases before <;> cases after <;> exact return_registers rfl rfl),
    rfl, rfl, rfl, rfl⟩, .cons (by cases before <;> cases after <;> rfl) .nil⟩

theorem saved_relocations (value : FullVal) : ∃ merged compacted : Relocation,
    List.Forall₂ (SavedContinuationRelocation merged (code .lifted) (code .merged))
      [targetMiddle .lifted, targetCaller .lifted value] [targetMiddle .merged, targetCaller .merged value] ∧
    List.Forall₂ (SavedContinuationRelocation compacted (code .merged) (code .compacted))
      [targetMiddle .merged, targetCaller .merged value] [targetMiddle .compacted, targetCaller .compacted value] :=
  ⟨savedLayout .lifted .merged, savedLayout .merged .compacted,
    .cons (middle_relocation _ _) (.cons (caller_relocation _ _ value) .nil),
    .cons (middle_relocation _ _) (.cons (caller_relocation _ _ value) .nil)⟩

theorem lifted_protection (value : FullVal) :
    List.Forall₂ SavedCallProtection [sourceMiddle, sourceCaller value]
      [targetMiddle .lifted, targetCaller .lifted value] :=
  .cons (.unprotected rfl rfl) (.cons (.guarded sourceHandler Stage.lifted.callEdge.handler [] rfl rfl rfl) .nil)

theorem landing_reads (stage : Stage) (value : FullVal) (extra : Nat) :
    (ssaCaught .lifted value extra).frame.regs Stage.lifted.savedSlot =
      (ssaCaught stage value extra).frame.regs stage.savedSlot := by
  have merged := (caller_relocation .lifted .merged value).landing rfl rfl badarith
  cases stage
  · rfl
  · exact merged.read rfl
  · exact merged.read_through ((caller_relocation .merged .compacted value).landing rfl rfl badarith) rfl rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
