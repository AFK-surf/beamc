import BeamcProofs.Opt.FullPassSound.All12.SroaPlanExecution
import BeamcProofs.Opt.Extracted.OptimizerStaticStage

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.SroaPlanExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa Extracted
open BeamcProofs.Ssa (add1_ok bind_eq_ok)

private theorem fold_one_inv {q : ssa.SsaProgram} {next : opt.facts.Facts}
    (run : ∃ st st', opt.fold_one input begun.fx 0#usize st = ok (q, next, st')) : q = input := by
  obtain ⟨⟨mid, original, cleaned, fold, selected, cleanup, output⟩⟩ := OptFold.row_of_run run
  have midSame : mid = input := congrArg Prod.fst (ok_injective (fold.symm.trans fold_function))
  subst mid
  have functionSame : original = sourceFunction := Option.some.inj (selected.symm.trans rfl)
  subst original
  have cleanedSame := ValidatedSteps.CleansTo.fixed cleanup_core_source schedule_source cleanup
  subst cleaned
  exact output.trans (Cleanup.replace_self selected)

private theorem fold_cursor {p : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize}
    (history : OptFold.History begun.p begun.fx p facts fi) :
    p = input ∧ ((facts = begun.fx ∧ fi = 0#usize) ∨ fi = 1#usize) := by
  induction history with
  | start => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | @step p next facts updated fi j _ inside run advanced ih =>
    rcases ih with ⟨rfl, ⟨rfl, rfl⟩ | rfl⟩
    · have saved := fold_one_inv run
      exact ⟨saved, .inr (UScalar.eq_of_val_eq (add1_ok _ _ advanced))⟩
    · change 1 < 1 at inside
      omega

theorem fold_checks {contract : ProgramPassContract} {source : Program} (lowered : CoreToFullSsa.program (funIndex := none) input external = some source) :
    OptFold.StaticInput contract begun external := by
  intro p q facts next fi history inside ran row
  rcases fold_cursor history with ⟨rfl, ⟨rfl, rfl⟩ | rfl⟩
  · have pSame := fold_one_inv ran
    rcases row with ⟨mid, original, cleaned, fold, selected, cleanup, _⟩
    have midSame : mid = input := congrArg Prod.fst (ok_injective (fold.symm.trans fold_function))
    subst mid
    have functionSame : original = sourceFunction := Option.some.inj (selected.symm.trans rfl)
    subst original
    have cleanedSame := ValidatedSteps.CleansTo.fixed cleanup_core_source schedule_source cleanup
    subst cleaned
    have resultLowered : CoreToFullSsa.program (funIndex := none) q external = some source := by
      change q = input at pSame
      rwa [pSame]
    exact ⟨⟨source, source, lowered, resultLowered,
      fun different => (different rfl).elim, fun different => (different rfl).elim⟩⟩
  · change 1 < 1 at inside
    omega

private theorem tco_cursor {before : opt.OptRun} {fi : Usize}
    (history : InlineTco.History folded before fi) :
    before = folded ∧ (fi = 0#usize ∨ fi = 1#usize) := by
  induction history with
  | start => exact ⟨rfl, .inl rfl⟩
  | @step before fi j p facts stats _ inside ran advanced ih =>
    rcases ih with ⟨rfl, rfl | rfl⟩
    · obtain ⟨rfl, rest⟩ := Prod.mk.inj (ok_injective (ran.symm.trans tco_one))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
      exact ⟨rfl, .inr (UScalar.eq_of_val_eq (add1_ok _ _ advanced))⟩
    · change 1 < 1 at inside
      omega

theorem tco_checks {source : Program} (lowered : CoreToFullSsa.program (funIndex := none) input external = some source) :
    InlineTco.StaticInput folded external := by
  intro before fi p facts stats history inside ran row
  rcases tco_cursor history with ⟨rfl, rfl | rfl⟩
  · have afterSame : p = input := congrArg Prod.fst (ok_injective (ran.symm.trans tco_one))
    rcases row with ⟨converted, tailFacts, beforeHoist, hoisted, resultFn, tails, starts, original,
      resumed, resumeCount, ranTco, selected, ranHoist, ranCleanup, _, read, ranResume⟩
    have originalFn : original = sourceFunction := Option.some.inj (read.symm.trans rfl)
    subst original
    obtain ⟨rfl, sameResumed⟩ := Prod.mk.inj (ok_injective (ranResume.symm.trans resume_run))
    subst resumed
    have unchangedSlot : Pipeline.replaceFunction folded.p 0#usize sourceFunction = folded.p :=
      Cleanup.replace_self read
    rw [unchangedSlot] at ranTco
    obtain ⟨rfl, same⟩ := Prod.mk.inj (ok_injective (ranTco.symm.trans tco_run))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    have selectedFn : beforeHoist = sourceFunction := Option.some.inj (selected.symm.trans rfl)
    subst beforeHoist
    obtain ⟨rfl, same⟩ := Prod.mk.inj (ok_injective (ranHoist.symm.trans hoist_run))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    have resultSame : resultFn = sourceFunction := by
      rcases ranCleanup with positive | unchanged
      · exact (lt_irrefl _ positive.1).elim
      · exact unchanged.2
    subst resultFn
    have sameHoisted : CoreToFullSsa.program (funIndex := none)
        (Pipeline.replaceFunction input 0#usize sourceFunction) external = some source := by
      rw [Cleanup.replace_self selected]
      exact lowered
    have resumedLowered : CoreToFullSsa.program (funIndex := none)
        (Pipeline.replaceFunction folded.p 0#usize sourceFunction) external = some source := by
      rw [unchangedSlot]
      exact lowered
    exact ⟨⟨source, source, source, source, resumedLowered, lowered, sameHoisted,
      afterSame.symm ▸ lowered, fun different => (different rfl).elim,
      fun different => (different unchangedSlot).elim, fun different => (different rfl).elim,
      fun different => (different rfl).elim⟩⟩
  · change 1 < 1 at inside
    omega

private theorem round_start {initial : opt.OptRun} {round : U32}
    (history : ScalarRounds.History prepared initial round) : initial = prepared := by
  induction history with
  | start => rfl
  | step _ _ ran _ ih =>
    cases ih
    exact ok_injective (ran.symm.trans stable_round)

private theorem pre_stable {fi : Usize} (inside : fi.val < output.functions.val.length) :
    opt.scalar_pre output prepared.fx fi prepared.st = ok (output, prepared.fx, prepared.st) :=
  (slot_cases inside).elim (fun first => first.symm ▸ pre_wrapper) (fun second => second.symm ▸ pre_worker)

private theorem post_stable {fi : Usize} (inside : fi.val < output.functions.val.length) :
    opt.scalar_post output prepared.fx fi prepared.st = ok (output, prepared.fx, prepared.st) :=
  (slot_cases inside).elim (fun first => first.symm ▸ post_wrapper) (fun second => second.symm ▸ post_worker)

private theorem speculation_stable {fi : Usize} (inside : fi.val < output.functions.val.length) :
    opt.scalar_spec prepared fi = ok prepared :=
  (slot_cases inside).elim (fun first => first.symm ▸ spec_wrapper) (fun second => second.symm ▸ spec_worker)

private theorem row_stays {after : opt.OptRun} {round : U32} {fi : Usize}
    (inside : fi.val < output.functions.val.length) (row : ScalarRounds.Row round prepared after fi) :
    after = prepared := by
  rcases row with ⟨p, fx, stats, specialized, ranPre, ranSpec, ranPost, install⟩
  obtain ⟨rfl, rest⟩ := Prod.mk.inj (ok_injective (ranPre.symm.trans (pre_stable inside)))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
  have specSame : specialized = prepared := by
    change (if round = 1#u32 then opt.scalar_spec prepared fi else ok prepared) = ok specialized at ranSpec
    split at ranSpec
    · exact ok_injective (ranSpec.symm.trans (speculation_stable inside))
    · exact (ok_injective ranSpec).symm
  subst specialized
  obtain ⟨pSame, rest⟩ := Prod.mk.inj (ok_injective (ranPost.symm.trans (post_stable inside)))
  obtain ⟨factsSame, statsSame⟩ := Prod.mk.inj rest
  rw [install, pSame, factsSame, statsSame]
  rfl

private theorem round_cursor {round : U32} {before : opt.OptRun} {fi : Usize}
    (sweep : ScalarRounds.Sweep prepared round before fi) : before = prepared := by
  induction sweep with
  | start => rfl
  | step _ inside row _ ih => cases ih; exact row_stays inside row

theorem round_checks {contract : ProgramPassContract} {target : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) output external = some target) :
    ScalarRounds.StaticInput contract prepared external := by
  intro round initial before after fi history sweep inside row
  cases round_start history
  cases round_cursor sweep
  have same := row_stays inside row
  subst after
  rcases row with ⟨p, fx, stats, specialized, ranPre, ranSpec, ranPost, install⟩
  obtain ⟨rfl, rest⟩ := Prod.mk.inj (ok_injective (ranPre.symm.trans (pre_stable inside)))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
  have specSame : specialized = prepared := by
    change (if round = 1#u32 then opt.scalar_spec prepared fi else ok prepared) = ok specialized at ranSpec
    split at ranSpec
    · exact ok_injective (ranSpec.symm.trans (speculation_stable inside))
    · exact (ok_injective ranSpec).symm
  subst specialized
  refine ⟨⟨target, target, lowered, lowered, fun different => (different rfl).elim, ?_,
    fun different => (different rfl).elim⟩⟩
  intro _
  change ScalarRounds.NoLoopEdits prepared fi
  rcases slot_cases inside with rfl | rfl
  · exact ⟨prepared.fx, spec_scan_wrapper⟩
  · exact ⟨prepared.fx, spec_scan_worker⟩

private theorem finish_sweep {p : ssa.SsaProgram} {i : Usize} (sweep : Finish.Sweep prepared.p p i) :
    p = output := by
  induction sweep with
  | start => rfl
  | step _ selected ran _ ih =>
    subst ih
    cases finish_one_stable selected ran
    exact Cleanup.replace_self selected

theorem finish_checks : Finish.StaticInput prepared external := by
  intro p i f cleaned forwarded g n sweep selected first forward last source lowered
  have same := finish_sweep sweep
  subst p
  cases cleanup_stable selected first
  have checked := forward_static selected
  obtain ⟨zero, sameFn⟩ := forward_stable selected forward
  subst forwarded
  cases cleanup_stable selected last
  have loweredSame : CoreToFullSsa.program (funIndex := none) (Pipeline.replaceFunction output i f) external = some source :=
    (Cleanup.replace_self selected).symm ▸ lowered
  exact ⟨zero, ⟨⟨source, source, loweredSame, loweredSame, checked,
    fun different => (different rfl).elim, fun different => (different rfl).elim⟩⟩⟩

end BeamcProofs.Opt.FullPassSound.SroaPlanExample
