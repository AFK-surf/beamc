import BeamcProofs.Opt.Extracted.ScalarPreStaticStage
import BeamcProofs.Opt.FullPassSound.All12.InlineTcoRunExample
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.Pre
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.PreStable
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.PostLoop

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.OptimizerMiddleExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn Dce
open InlineAndTco InlineAndTco.TailCall
open InlineTcoExample (external after_verified converted_no_primitive loop_segments_fit)
open Pipeline (replaceFunction)

private theorem source_ids : FunctionIds prepared.p := by
  intro i f selected
  change [withLoopHeader][i]? = some f at selected
  cases i with
  | zero =>
    cases Option.some.inj selected
    rfl
  | succ i => simp at selected

private theorem export_arity {source : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) prepared.p external = some source) :
    ExportArity prepared.p source withLoopHeader := by
  apply export_arity_of_table lowered source_ids (fi := 0#usize) rfl (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify after_verified)
  · intro m n a id named _ f selected
    have same : withLoopHeader = f := Option.some.inj selected
    subst f
    rw [CoreToFullSsa.programLink_exportId] at named
    obtain ⟨⟨modAtom, funAtom, arity, slot⟩, member, named⟩ := List.exists_of_findSome?_eq_some named
    change (modAtom, funAtom, arity, slot) ∈ [(25#u32, 26#u32, 1#u32, 0#u32)] at member
    cases List.mem_singleton.mp member
    simp at named
    exact named.2.2.1
  · intro _ _ _ impossible
    cases impossible

private theorem dce_checks {source : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) prepared.p external = some source)
    (run : DceExecution prepared.p stable.p 0#usize) : Dce.StaticInput run source := by
  have same : withLoopHeader = run.original := Option.some.inj run.sourceAt
  refine ⟨same ▸ (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify after_verified), ?_, ?_, ?_, ?_, ?_, source_ids, same ▸ export_arity lowered⟩
  · rw [← same]
    change 1 < 2 ^ 32
    decide
  · rw [← same]
    change 2 ≤ 2 ^ 32
    decide
  · decide
  · intro m pc body _ read
    exact (converted_no_primitive lowered read).elim
  · rw [← same]
    exact fun _ => loop_segments_fit

private theorem no_schedule : Cleanup.NoSchedulableArithmetic tcoAfterFn := by
  intro row member instruction present candidate
  change row ∈ [tcoAfterFn.blocks.val[0]'(by decide), tcoAfterFn.blocks.val[1]'(by decide)] at member
  rcases List.mem_cons.mp member with rfl | member
  · change instruction ∈ [] at present
    cases present
  · cases List.mem_singleton.mp member
    change instruction ∈ [ssa.SsaInstr.RedsCheck 1#u32] at present
    cases List.mem_singleton.mp present
    intro impossible
    have impossibleResult : (none : Option _) = some candidate := ok_injective impossible
    cases impossibleResult

private theorem cleanup_checks {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) prepared.p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) stable.p external = some target)
    (phases : Cleanup.Execution withLoopHeader tcoAfterFn) :
    Nonempty (Cleanup.StaticInput prepared.p 0#usize phases external source) := by
  rcases phases with ⟨first, merged, pruned, swept, _, pruneFirst, merge, pruneSecond,
    sweepFirst, sweepSecond⟩
  have hfirst := ok_injective (pruneFirst.symm.trans keepLoopReachability)
  subst first
  have hmerge : merged = withLoopHeader :=
    congrArg Prod.snd (ok_injective (merge.symm.trans keepLoopBlocks))
  subst merged
  have hprune := ok_injective (pruneSecond.symm.trans keepLoopReachability)
  subst pruned
  have hsweep := ok_injective (sweepFirst.symm.trans removeDeadLoopParameter)
  subst swept
  have kept : replaceFunction prepared.p 0#usize withLoopHeader = prepared.p :=
    Cleanup.replace_self rfl
  have removed : replaceFunction prepared.p 0#usize tcoAfterFn = stable.p := rfl
  refine ⟨{
    facts := BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify after_verified
    rows := by unfold BeamcProofs.Opt.Preserve.RowsFit; decide
    prunedCode := source
    mergedCode := source
    prunedAgainCode := source
    firstSweepCode := target
    lastSweepCode := target
    prunedLowered := kept.symm ▸ before
    mergedLowered := kept.symm ▸ before
    prunedAgainLowered := kept.symm ▸ before
    firstSweepLowered := removed.symm ▸ after
    lastSweepLowered := removed.symm ▸ after
    firstPrune := fun different => (different rfl).elim
    merge := fun different => (different rfl).elim
    secondPrune := fun different => (different rfl).elim
    firstSweep := ?_
    secondSweep := fun different => (different rfl).elim }⟩
  rw [kept, removed]
  exact fun _ => ⟨fun run =>
    let si := dce_checks before run
    ⟨si.declarations, si.omitted, si.ids, si.exported⟩⟩

theorem first_pre_checks {contract : ProgramPassContract} {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) prepared.p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) stable.p external = some target)
    (phases : ScalarPre.Execution prepared.p stable.p 0#usize prepared.fx stable.fx) :
    Nonempty (ScalarPre.StaticInput contract phases external) := by
  rcases phases with ⟨cmp, cmpInput, cmpFacts, _, reset, compare, foldInput, _, fixed,
    folded, foldFacts, foldRun, first, cleaned, selected, cleanup, phis, phiFacts, phiCount, phiRun,
    unboxed, _, unbox, second, last, selectedLast, finishCleanup, _⟩
  have resetSame := ok_injective (reset.symm.trans resetFirst)
  subst cmpInput
  obtain ⟨_, h⟩ := Prod.mk.inj (ok_injective (compare.symm.trans canonFirst))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_injective (fixed.symm.trans fixpointFirst))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_injective (foldRun.symm.trans foldFirst))
  have firstSame : first = withLoopHeader := Option.some.inj (selected.symm.trans rfl)
  subst first
  have cleanSame := ValidatedSteps.CleansTo.fixed cleanupCoreLoopHeader scheduleStable cleanup
  subst cleaned
  change opt.sroa.sroa_phis stable.p 0#usize stable.fx = _ at phiRun
  obtain ⟨rfl, h⟩ := Prod.mk.inj (ok_injective (phiRun.symm.trans phiStable))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  have unboxedSame : unboxed = stable.p :=
    congrArg (fun result => result.2.1) (ok_injective (unbox.symm.trans unboxStable))
  subst unboxed
  have secondSame : second = tcoAfterFn := Option.some.inj (selectedLast.symm.trans rfl)
  subst second
  have lastSame := ValidatedSteps.CleansTo.fixed cleanupCoreStable scheduleStable finishCleanup
  subst last
  exact ⟨{
    foldedCode := source
    firstCleanCode := target
    unboxedCode := target
    foldedLowered := before
    firstCleanLowered := after
    unboxedLowered := after
    fold := fun different => (different rfl).elim
    cleanupFirst := fun _ => .phases fun steps => Cleanup.ScheduledInput.ofCleanup steps cleanupCoreLoopHeader
      (fun phases => Classical.choice (cleanup_checks before after phases)) no_schedule rfl
    phis := .unchanged rfl
    unbox := fun different => (different rfl).elim
    cleanupSecond := fun different => (different rfl).elim }⟩

end BeamcProofs.Opt.FullPassSound.OptimizerMiddleExample
