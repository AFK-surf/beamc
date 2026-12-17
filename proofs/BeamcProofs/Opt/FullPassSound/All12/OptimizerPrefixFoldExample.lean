import BeamcProofs.Opt.Extracted.OptFoldStaticStage
import BeamcProofs.Opt.FullPassSound.All12.InlineTcoRunExample

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 1000000

namespace BeamcProofs.Opt.FullPassSound.OptimizerPrefixExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open InlineAndTco InlineAndTco.TailCall
open InlineTcoExample (external)
open BeamcProofs.Ssa (add1_ok)
open scoped OptimizerFixture.Evaluation

attribute [local cbv_opaque] tcoAtomTable

private theorem fold_function_run : opt.fold.fold_function begun.p 0#usize begun.fx true =
    ok (begun.p, begun.fx) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem cleanup_core_run : opt.rewrite.cleanup tcoBeforeFn = ok tcoBeforeFn := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem schedule_run :
    opt.rewrite.schedule_coalesce_adjacent_arith tcoBeforeFn = ok (0#u32, tcoBeforeFn) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem fold_one_run {q : ssa.SsaProgram} {facts : opt.facts.Facts}
    (actual : ∃ st st', opt.fold_one begun.p begun.fx 0#usize st = ok (q, facts, st')) :
    q = begun.p ∧ facts = begun.fx := by
  obtain ⟨⟨mid, original, cleaned, foldRun, selected, cleanup, output⟩⟩ := OptFold.row_of_run actual
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_injective (foldRun.symm.trans fold_function_run))
  have same : original = tcoBeforeFn := Option.some.inj (selected.symm.trans rfl)
  subst original
  have same := ValidatedSteps.CleansTo.fixed cleanup_core_run schedule_run cleanup
  subst cleaned
  exact ⟨output.trans (Cleanup.replace_self selected), rfl⟩

private theorem fold_history {p : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize}
    (history : OptFold.History begun.p begun.fx p facts fi) :
    p = begun.p ∧ facts = begun.fx ∧ (fi = 0#usize ∨ fi = 1#usize) := by
  induction history with
  | start => exact ⟨rfl, rfl, .inl rfl⟩
  | @step _ _ _ _ _ nextIndex _ inside actual advance ih =>
    rcases ih with ⟨rfl, rfl, rfl | rfl⟩
    · obtain ⟨rfl, rfl⟩ := fold_one_run actual
      exact ⟨rfl, rfl, .inr (UScalar.eq_of_val_eq (add1_ok _ _ advance))⟩
    · change 1 < 1 at inside
      omega

theorem fold_checks {contract : ProgramPassContract} {source : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) begun.p external = some source) :
    OptFold.StaticInput contract begun external := by
  intro p q facts next fi history inside actual
  rcases fold_history history with ⟨rfl, rfl, rfl | rfl⟩
  swap
  · change 1 < 1 at inside
    omega
  obtain ⟨rfl, rfl⟩ := fold_one_run actual
  rintro ⟨mid, original, cleaned, foldRun, selected, cleanup, _⟩
  have same : mid = begun.p := congrArg Prod.fst (ok_injective (foldRun.symm.trans fold_function_run))
  subst mid
  have same : original = tcoBeforeFn := Option.some.inj (selected.symm.trans rfl)
  subst original
  have same : cleaned = tcoBeforeFn := ValidatedSteps.CleansTo.fixed cleanup_core_run schedule_run cleanup
  subst cleaned
  exact ⟨{
    foldedCode := source
    resultCode := source
    foldedLowered := lowered
    resultLowered := lowered
    fold := fun different => (different rfl).elim
    cleanup := fun different => (different rfl).elim }⟩

end BeamcProofs.Opt.FullPassSound.OptimizerPrefixExample
