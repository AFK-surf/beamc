import BeamcProofs.Opt.Extracted.CleanupStaticStage
import BeamcProofs.Opt.FullPassSound.All12.CleanupStaticRunExample

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.CleanupStaticExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa Extracted
open Pipeline (replaceFunction)
open Dce.ProductionExample

private theorem kept : replaceFunction input 0#usize beforeFn = input :=
  Cleanup.replace_self rfl

private theorem cleaned : replaceFunction input 0#usize afterFn = output := writeback

private theorem no_schedule : Cleanup.NoSchedulableArithmetic afterFn := by
  intro row member instruction present _
  have empty : ∀ block ∈ afterFn.blocks.val, block.instrs.val = [] := by
    intro block found
    simp [afterFn] at found
    subst block
    rfl
  rw [empty row member] at present
  cases present

private noncomputable def static_input {target : Program}
    (lowered : CoreToFullSsa.program output external = some target)
    (phases : Cleanup.Execution beforeFn afterFn) :
    Cleanup.StaticInput input 0#usize phases external referenceInput := by
  rcases phases with ⟨firstPrune, merged, secondPrune, firstSweep, secondSweep, merges, swaps,
    pruneFirst, merge, pruneSecond, sweepFirst, sweepSecond, schedule⟩
  have firstSame := Result.ok_injective (pruneFirst.symm.trans prune_preserves_entry)
  subst firstPrune
  have mergeSame : merged = beforeFn :=
    congrArg Prod.snd (Result.ok_injective (merge.symm.trans merge_preserves_entry))
  subst merged
  have secondSame := Result.ok_injective (pruneSecond.symm.trans prune_preserves_entry)
  subst secondPrune
  have firstSwept := Result.ok_injective (sweepFirst.symm.trans removes_dead_constant)
  subst firstSweep
  have secondSwept := Result.ok_injective (sweepSecond.symm.trans retains_return)
  subst secondSweep
  refine {
    facts := BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified
    rows := by unfold BeamcProofs.Opt.Preserve.RowsFit; decide
    prunedCode := referenceInput
    mergedCode := referenceInput
    prunedAgainCode := referenceInput
    firstSweepCode := target
    lastSweepCode := target
    prunedLowered := kept.symm ▸ lower_input
    mergedLowered := kept.symm ▸ lower_input
    prunedAgainLowered := kept.symm ▸ lower_input
    firstSweepLowered := cleaned.symm ▸ lowered
    lastSweepLowered := cleaned.symm ▸ lowered
    firstPrune := fun unequal => (unequal rfl).elim
    merge := fun unequal => (unequal rfl).elim
    secondPrune := fun unequal => (unequal rfl).elim
    firstSweep := ?_
    secondSweep := fun unequal => (unequal rfl).elim
    noSchedule := no_schedule }
  rw [kept]
  exact fun _ => ⟨fun run =>
    let si := Dce.ProductionExample.static_input run
    ⟨si.declarations, si.omitted, si.ids, si.exported⟩⟩

theorem cleanup_stage (contract : ProgramPassContract) :
    ∃ target, CoreToFullSsa.program output external = some target ∧
      ProductionOptStage contract referenceInput target := by
  obtain ⟨target, after⟩ := lower_output
  exact ⟨target, after, .ofCleanupStatic cleanup_removes_constant rfl lower_input
    (cleaned.symm ▸ after) (by intro _ _ _ _ impossible; cases impossible) (static_input after)⟩

end BeamcProofs.Opt.FullPassSound.CleanupStaticExample
