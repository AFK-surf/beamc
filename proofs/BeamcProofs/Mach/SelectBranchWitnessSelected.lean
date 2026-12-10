import BeamcProofs.Mach.SelectBranchWitnessBlocks

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 2000000

private theorem selectionSucceeds : ∃ sel,
    mach.select_function_blocks prologue subtractLive offsets 0#usize = ok (.Ok sel) ∧
      readOutput sel = blockOutput := by
  have projected := blockOutputRun
  unfold selectBlockOutput at projected
  obtain ⟨result, run, projected⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp projected
  cases result with
  | Ok out =>
    change ok (readOutput out) = ok blockOutput at projected
    exact ⟨out, run, Result.ok_injective projected⟩
  | Err error =>
    change (fail .panic : Result BlockOutput) = ok blockOutput at projected
    have impossible := congrArg Aeneas.Std.Option.ofResult projected
    change (none : Option BlockOutput) = some blockOutput at impossible
    cases impossible

noncomputable def selected : mach.Sel := selectionSucceeds.choose

theorem selectBlocksRun :
    mach.select_function_blocks prologue subtractLive offsets 0#usize = ok (.Ok selected) :=
  selectionSucceeds.choose_spec.1

private theorem readSelected : readOutput selected = blockOutput :=
  selectionSucceeds.choose_spec.2

theorem selectedOps : selected.ops = blockOutput.hot := congrArg BlockOutput.hot readSelected
theorem selectedCold : selected.cold = blockOutput.cold := congrArg BlockOutput.cold readSelected
theorem selectedPropagation : selected.propagate_used = false := congrArg BlockOutput.propagation readSelected
theorem selectedPropagationLabel : selected.propagate = 3#u32 := congrArg BlockOutput.propagationLabel readSelected
theorem selectedSkipped : selected.skipped_safepoints = vec [] := congrArg BlockOutput.skipped readSelected
theorem selectedRejoin : selected.rejoin = vec [] := congrArg BlockOutput.rejoin readSelected
theorem selectedTables : selected.jump_tables = vec [] := congrArg BlockOutput.tables readSelected
theorem selectedLabels : selected.next_label = 6#u32 := congrArg BlockOutput.labels readSelected
theorem selectedPrimitives : selected.prims = vec [] := congrArg BlockOutput.primitives readSelected
theorem selectedOwners : selected.sp_owner = vec [] := congrArg BlockOutput.owners readSelected

theorem mergedRun :
    mach.merge_function_ops 8#u32 0#usize blockOutput.hot blockOutput.cold = ok mergedOps := by
  selector_eval

theorem selectedMerge :
    mach.merge_function_ops 8#u32 0#usize selected.ops selected.cold = ok mergedOps := by
  rw [selectedOps, selectedCold]
  exact mergedRun

end BeamcProofs.Mach.SelectRefinement.BranchWitness
