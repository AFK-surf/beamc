import BeamcProofs.Opt.Extracted.ScalarPostStaticStage
import BeamcProofs.Opt.FullPassSound.All12.ScalarPostRunExample

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.ScalarPostExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted ScalarPost Gvn.ProductionExample
open Fold.PeepholeExample (facts)
open Pipeline (replaceFunction)

private theorem kept : replaceFunction output 0#usize afterFn = output :=
  Cleanup.replace_self rfl

private theorem selected_output {f : ssa.SsaFunction}
    (selected : output.functions.val[(0#usize).val]? = some f) : f = afterFn :=
  Option.some.inj (selected.symm.trans rfl)

private noncomputable def static_input {source target : Program}
    (lowerSource : CoreToFullSsa.program (funIndex := none) input external = some source)
    (lowerTarget : CoreToFullSsa.program (funIndex := none) output external = some target)
    (phases : Execution input output 0#usize facts afterFacts) :
    StaticInput phases beforeFn external := by
  rcases phases with ⟨peeled, numbered, hoisted, localFacts, refreshed, refreshedFacts,
    beforeFirst, firstClean, beforeSecond, secondClean, sunk, removed, moved, boxes, peephole, gvn,
    firstSelected, cleanupFirst, localFixpoint, licm, secondSelected, cleanupSecond, sinkSelected,
    sink, saved⟩
  obtain ⟨peeledEq, factsEq⟩ := Prod.mk.inj (Result.ok_injective (peephole.symm.trans peephole_keeps_constants))
  subst peeled localFacts
  have same : numbered = output := congrArg Prod.snd (Result.ok_injective (gvn.symm.trans removed_one))
  subst numbered
  have same := selected_output firstSelected
  subst beforeFirst
  have same := (ValidatedSteps.CleansTo.fixed cleanup_core_keeps_returned_constant
    schedule_keeps_returned_constant cleanupFirst)
  subst firstClean
  rw [kept] at localFixpoint licm
  obtain ⟨refreshedEq, refreshedFactsEq⟩ :=
    Prod.mk.inj (Result.ok_injective (localFixpoint.symm.trans local_fixpoint_refines_constant))
  subst refreshed refreshedFacts
  have same : hoisted = output := congrArg (fun result => result.2.1)
    (Result.ok_injective (licm.symm.trans licm_has_no_loop))
  subst hoisted
  have same := selected_output secondSelected
  subst beforeSecond
  have same := (ValidatedSteps.CleansTo.fixed cleanup_core_keeps_returned_constant
    schedule_keeps_returned_constant cleanupSecond)
  subst secondClean
  have same : sunk = afterFn := congrArg Prod.snd (Result.ok_injective (sink.symm.trans sink_has_no_box))
  subst sunk
  exact {
    peeledCode := source
    numberedCode := target
    firstCleanCode := target
    hoistedCode := target
    secondCleanCode := target
    peeledLowered := lowerSource
    numberedLowered := lowerTarget
    firstCleanLowered := kept.symm ▸ lowerTarget
    hoistedLowered := lowerTarget
    secondCleanLowered := kept.symm ▸ lowerTarget
    peephole := fun different => (different rfl).elim
    gvn := fun _ => verifiedInput
    cleanupFirst := fun different => (different rfl).elim
    licm := fun different => (different kept).elim
    second := fun different => by
      rcases different with different | different <;> exact (different rfl).elim
    cleanupSecond := fun different => (different rfl).elim
    sink := fun different => (different rfl).elim }

/-- Exercise the full production driver's six phases at both word sizes. -/
theorem duplicate_constant_stage_with_stats (contract : ProgramPassContract) (stats : opt.OptStats)
    {nextCount : U32} (next : stats.gvn_removed + 1#u32 = ok nextCount) (off : stats.opt_verify_on = false) :
    ∃ source target, CoreToFullSsa.program (funIndex := none) input external = some source ∧
      CoreToFullSsa.program (funIndex := none) output external = some target ∧
      ProductionOptStage contract source target := by
  obtain ⟨source, sourceLowered⟩ := lower_before
  obtain ⟨target, targetLowered⟩ := lower_after
  exact ⟨source, target, sourceLowered, targetLowered,
    .ofScalarPostStatic (scalar_post_removes_duplicate stats next off) rfl sourceLowered targetLowered
      (by intro _ _ _ _ impossible; cases impossible) (static_input sourceLowered targetLowered)⟩

theorem duplicate_constant_stage (contract : ProgramPassContract) :
    ∃ stats finalStats source target,
      opt.OptStats.Insts.CoreDefaultDefault.default = ok stats ∧
      opt.scalar_post input facts 0#usize stats = ok (output, afterFacts, finalStats) ∧
      input ≠ output ∧
      ssa.verify.verify_code beforeFn = ok 0#u8 ∧ ssa.verify.verify_code afterFn = ok 0#u8 ∧
      CoreToFullSsa.program (funIndex := none) input external = some source ∧
      CoreToFullSsa.program (funIndex := none) output external = some target ∧
      ProductionOptStage contract source target := by
  obtain ⟨stats, defaultRun, next, off⟩ := default_stats_start_at_zero
  obtain ⟨source, target, before, after, stage⟩ := duplicate_constant_stage_with_stats contract stats next off
  exact ⟨stats, _, source, target, defaultRun, scalar_post_removes_duplicate stats next off, changed,
    verifiedInput.checked _ rfl, after_verified, before, after, stage⟩

/-- The same recorded post-pass can certify the single GVN deletion
from its endpoints and verified input. -/
theorem duplicate_constant_recorded_gvn (contract : ProgramPassContract) :
    ∃ stats finalStats source target,
      opt.OptStats.Insts.CoreDefaultDefault.default = ok stats ∧
      opt.scalar_post input facts 0#usize stats = ok (output, afterFacts, finalStats) ∧
      (∃ phases : Execution input output 0#usize facts afterFacts, GvnOnly phases) ∧
      CoreToFullSsa.program (funIndex := none) input external = some source ∧
      CoreToFullSsa.program (funIndex := none) output external = some target ∧
      ProductionOptStage contract source target := by
  obtain ⟨stats, defaultRun, next, off⟩ := default_stats_start_at_zero
  have ran := scalar_post_removes_duplicate stats next off
  obtain ⟨phases⟩ := execution ran
  have peeled : phases.peeled = input :=
    congrArg Prod.fst (ok_injective (phases.peephole.symm.trans peephole_keeps_constants))
  have gvn : opt.gvn.gvn input 0#usize = ok (phases.removed, phases.numbered) :=
    (congrArg (fun p => opt.gvn.gvn p 0#usize) peeled.symm).trans phases.gvn
  have result := ok_injective (gvn.symm.trans removed_one)
  have count : phases.removed = 1#u32 := congrArg Prod.fst result
  have numbered : phases.numbered = output := congrArg Prod.snd result
  have positive : 0#u32 < phases.removed := by rw [count]; scalar_tac
  have checks : GvnOnly phases := ⟨positive, peeled, numbered, peeled.symm ▸ verifiedInput⟩
  obtain ⟨source, before⟩ := lower_before
  obtain ⟨target, after⟩ := lower_after
  exact ⟨stats, _, source, target, defaultRun, ran, ⟨phases, checks⟩, before, after,
    checks.stage before after (by intro _ _ _ _ impossible; cases impossible)⟩

end BeamcProofs.Opt.FullPassSound.ScalarPostExample
