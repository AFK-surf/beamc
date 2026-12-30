import BeamcProofs.Opt.Extracted.InlineTcoStaticStage
import BeamcProofs.Opt.FullPassSound.All12.InlineTcoRunExample

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.InlineTcoExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open InlineAndTco InlineAndTco.TailCall
open Pipeline (replaceFunction)
open BeamcProofs.Ssa (add1_ok)

private def afterRow : opt.OptRun :=
  { folded with p := converted.p, fx := rowFacts, st := converted.st }

private theorem fixture_history {current : opt.OptRun} {i : Usize}
    (history : InlineTco.History folded current i) :
    (current = folded ∧ i = 0#usize) ∨ (current = afterRow ∧ i = 1#usize) := by
  induction history with
  | start => exact .inl ⟨rfl, rfl⟩
  | @step current i nextIndex p facts stats _ inBounds run advance ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨rfl, rest⟩ := Prod.mk.inj (ok_injective (run.symm.trans row_run))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
      have index : nextIndex.val = (1#usize).val := add1_ok _ _ advance
      exact .inr ⟨rfl, UScalar.eq_of_val_eq index⟩
    · change 1 < 1 at inBounds
      omega

private theorem original_at {f : ssa.SsaFunction}
    (selected : folded.p.functions.val[(0#usize).val]? = some f) : f = tcoBeforeFn :=
  Option.some.inj (selected.symm.trans rfl)

private theorem header_at {f : ssa.SsaFunction}
    (selected : converted.p.functions.val[(0#usize).val]? = some f) : f = withLoopHeader :=
  Option.some.inj (selected.symm.trans rfl)

private theorem tco_checks : InlineTco.TailChecks folded.p 0#usize := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f read
    rw [original_at read]
    exact before_verified
  · intro f read
    rw [original_at read]
    change 1 < 2 ^ 32
    decide
  · intro index f read
    have h := (List.getElem?_eq_some_iff.mp read).1
    change index < 1 at h
    have indexZero : index = (0#usize).val := by change index = 0; omega
    subst indexZero
    rw [original_at read]
    rfl
  · intro m n arity id found _ f read
    rw [CoreToFullSsa.programLink_exportId] at found
    obtain ⟨⟨modAtom, funAtom, ar, slot⟩, member, named⟩ := List.exists_of_findSome?_eq_some found
    change (modAtom, funAtom, ar, slot) ∈ [(25#u32, 26#u32, 1#u32, 0#u32)] at member
    cases List.mem_singleton.mp member
    simp at named
    rw [original_at read]
    exact named.2.2.1
  · intro f entry read entryAt
    have same := original_at read
    subst f
    have entryEq : entry = tcoBeforeFn.blocks.val[0]'(by decide) :=
      Option.some.inj (entryAt.symm.trans rfl)
    subst entry
    change 2 ≤ U32.max
    scalar_tac
  · intro f read
    rw [original_at read]
    rfl

theorem checked_fixture {target : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) converted.p external = some target) :
    InlineTco.StaticInput folded external := by
  intro before fi p fx stats prior inBounds actual
  rcases fixture_history prior with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  swap
  · change 1 < 1 at inBounds
    omega
  obtain ⟨rfl, rest⟩ := Prod.mk.inj (ok_injective (actual.symm.trans row_run))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
  intro row
  rcases row with ⟨middle, tailFacts, beforeHoist, hoisted, final, tails, starts, original, resumed,
    resumeCount, tco, selected, hoist, cleanup, result, read, resume⟩
  have sameOriginal := original_at read
  subst original
  obtain ⟨rfl, sameResumed⟩ := Prod.mk.inj (ok_injective (resume.symm.trans resume_run))
  subst resumed
  have unchangedSlot : replaceFunction folded.p 0#usize tcoBeforeFn = folded.p :=
    Cleanup.replace_self read
  rw [unchangedSlot] at tco
  have tailResult := (Prod.mk.inj (ok_injective (tco.symm.trans tco_run))).2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj tailResult
  have same := header_at selected
  subst beforeHoist
  obtain ⟨startsZero, rest⟩ := Prod.mk.inj (ok_injective (hoist.symm.trans hoist_run))
  subst starts
  have same : hoisted = withLoopHeader := congrArg Prod.fst rest
  subst hoisted
  obtain ⟨source, before⟩ := lower_before
  rcases cleanup with ⟨impossible, _⟩ | ⟨_, rfl⟩
  · exact (lt_irrefl _ impossible).elim
  · have stored : replaceFunction converted.p 0#usize withLoopHeader = converted.p :=
      Cleanup.replace_self rfl
    exact ⟨{
      resumedCode := source
      convertedCode := target
      hoistedCode := target
      resultCode := target
      resumedLowered := unchangedSlot.symm ▸ before
      convertedLowered := lowered
      hoistedLowered := stored.symm ▸ lowered
      resultLowered := lowered
      resume := fun different => (different rfl).elim
      tail := fun _ => unchangedSlot.symm ▸ tco_checks
      hoist := fun different => (different rfl).elim
      cleanup := fun different => (different rfl).elim }⟩

/-- The full extracted driver turns the self tail call into a charged loop.
Both platform widths execute the driver and each endpoint passes verification. -/
theorem self_tail_call_stage (contract : ProgramPassContract) :
    ∃ source target,
      opt.opt_inline_tco folded = ok converted ∧ folded.p ≠ converted.p ∧
      ssa.verify.verify_code tcoBeforeFn = ok 0#u8 ∧
      ssa.verify.verify_code withLoopHeader = ok 0#u8 ∧
      CoreToFullSsa.program (funIndex := none) folded.p external = some source ∧
      CoreToFullSsa.program (funIndex := none) converted.p external = some target ∧
      ProductionOptStage contract source target := by
  obtain ⟨source, before⟩ := lower_before
  obtain ⟨target, after⟩ := lower_after
  exact ⟨source, target, tcoEval, changed, before_verified, after_verified, before, after,
    .ofOptInlineTcoStatic tcoEval (InlineTco.CheckedKeys.of_empty rfl) before after
      (by intro _ _ _ _ impossible; cases impossible) (checked_fixture after)⟩

end BeamcProofs.Opt.FullPassSound.InlineTcoExample
