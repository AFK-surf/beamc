import BeamcProofs.Opt.Extracted.FinishStaticStage
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.Finish

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.OptimizerFinishExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open InlineAndTco InlineAndTco.TailCall
open BeamcProofs.Ssa (add1_ok bind_eq_ok)

private theorem stable_forwarding : FinishForwarding.StaticInput tcoAfterFn := by
  have empty : FinishForwarding.NoCountedLoops tcoAfterFn := by
    obtain ⟨graph, cfg, rest⟩ := (bind_eq_ok _ _ _).mp unrollScanStable
    obtain ⟨loops, natural, rest⟩ := (bind_eq_ok _ _ _).mp rest
    obtain ⟨defs, sites, ran⟩ := (bind_eq_ok _ _ _).mp rest
    exact ⟨graph, loops, defs, cfg, natural, sites, ran⟩
  exact ⟨empty, rematStable⟩

private theorem stableFn : FinishForwarding.Stable tcoAfterFn :=
  ⟨cleanupCoreStable, scheduleStable, forwardOffStable, stable_forwarding⟩

private theorem stable_slot {f : ssa.SsaFunction}
    (selected : stable.p.functions.val[(0#usize : Usize).val]? = some f) : f = tcoAfterFn := by
  change some tcoAfterFn = some f at selected
  exact (Option.some.inj selected).symm

private theorem cursor {p : ssa.SsaProgram} {i : Usize} (run : Finish.Sweep stable.p p i) :
    p = stable.p ∧ (i = 0#usize ∨ i = 1#usize) := by
  induction run with
  | start => exact ⟨rfl, .inl rfl⟩
  | @step p i j f g _ selected ran step ih =>
    rcases ih with ⟨rfl, rfl | rfl⟩
    · have function := stable_slot selected
      subst f
      have unchanged := stableFn.finishes ran
      subst g
      exact ⟨Cleanup.replace_self selected, .inr (UScalar.eq_of_val_eq (add1_ok _ j step))⟩
    · change none = some f at selected
      cases selected

theorem checked (external : Exports) : Finish.StaticInput stable external := by
  intro p i f cleaned forwarded g n run selected first forward last source lowered
  rcases cursor run with ⟨rfl, rfl | rfl⟩
  · have sameFn := stable_slot selected
    subst f
    have sameClean := stableFn.cleans first
    subst cleaned
    have ⟨sameCount, sameForward⟩ := stableFn.forwards forward
    subst forwarded
    have sameResult := stableFn.cleans last
    subst g
    have sameCode : CoreToFullSsa.program (funIndex := none) (Pipeline.replaceFunction stable.p 0#usize tcoAfterFn)
        external = some source := by
      rw [Cleanup.replace_self selected]
      exact lowered
    exact ⟨sameCount, ⟨⟨source, source, sameCode, sameCode, stable_forwarding,
      fun changed => (changed rfl).elim, fun changed => (changed rfl).elim⟩⟩⟩
  · change none = some f at selected
    cases selected

end BeamcProofs.Opt.FullPassSound.OptimizerFinishExample
