import BeamcProofs.Opt.FullPassSound.All12.OptFoldRunExample
import BeamcProofs.Opt.FullPassSound.All12.OptFoldCleanupStageExample
import BeamcProofs.Opt.FullPassSound.All12.FoldLiteralStageExample

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.OptFoldExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted FoldLiteralExample
open BeamcProofs.Ssa (add1_ok)

private theorem fixture_history {p : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize}
    (history : OptFold.History input initialFacts p facts fi) :
    (p = input ∧ facts = initialFacts ∧ fi = 0#usize) ∨
      (p = cleaned ∧ facts = finalFacts ∧ fi = 1#usize) := by
  induction history with
  | start => exact .inl ⟨rfl, rfl, rfl⟩
  | @step _ _ _ _ _ nextIndex _ inBounds actual advance ih =>
    rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_injective (actual.symm.trans fold_one_run))
      have atOne : nextIndex.val = (1#usize).val := add1_ok _ _ advance
      exact .inr ⟨rfl, rfl, UScalar.eq_of_val_eq atOne⟩
    · change 1 < 1 at inBounds
      omega

private theorem checked_fixture {mid target : Program} (stats : opt.OptStats)
    (folded : CoreToFullSsa.program output external = some mid)
    (lowered : CoreToFullSsa.program cleaned external = some target) :
    OptFold.StaticInput (initial stats) external := by
  intro p q facts next fi prior inside actual
  rcases fixture_history prior with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  swap
  · change 1 < 1 at inside
    omega
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_injective (actual.symm.trans fold_one_run))
  rintro ⟨intermediate, beforeCleanup, result, ran, selected, cleanup, saved⟩
  have same : intermediate = output :=
    congrArg Prod.fst (ok_injective (ran.symm.trans fold_run))
  subst intermediate
  have same : beforeCleanup = afterFn := Option.some.inj (selected.symm.trans rfl)
  subst beforeCleanup
  have same := ok_injective (cleanup.symm.trans cleanup_removes_raw)
  subst result
  exact ⟨{
    foldedCode := mid
    resultCode := target
    foldedLowered := folded
    resultLowered := lowered
    fold := fun _ => literal_checks
    cleanup := fun _ steps => Cleanup.ScheduledInput.ofCleanup steps cleanup_core_removes_raw
      (cleanup_checks folded lowered) no_schedule }⟩

/-- Under both word widths the real Fold driver replaces the box by the
tagged literal and removes the now-unused raw literal in cleanup. -/
theorem fold_and_cleanup_stage (contract : ProgramPassContract) (stats : opt.OptStats) :
    ∃ source target,
      opt.opt_fold (initial stats) = ok (finished stats) ∧ input ≠ cleaned ∧
      ssa.verify.verify_code beforeFn = ok 0#u8 ∧
      ssa.verify.verify_code cleanedFn = ok 0#u8 ∧
      CoreToFullSsa.program input external = some source ∧
      CoreToFullSsa.program cleaned external = some target ∧
      ProductionOptStage contract source target := by
  obtain ⟨source, before⟩ := lower_before
  obtain ⟨mid, folded⟩ := lower_after
  obtain ⟨target, after⟩ := lower_cleaned
  exact ⟨source, target, opt_fold_run stats, changed, before_verified, cleaned_verified, before, after,
    .ofOptFoldStatic (opt_fold_run stats) before after
      (by intro _ _ _ _ impossible; cases impossible) (checked_fixture stats folded after)⟩

end BeamcProofs.Opt.FullPassSound.OptFoldExample
