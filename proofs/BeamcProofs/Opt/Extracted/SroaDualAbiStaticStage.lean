import BeamcProofs.Opt.Extracted.PipelineSroa
import BeamcProofs.Opt.Extracted.SroaRunStage
import BeamcProofs.Opt.Extracted.DualAbiRedirect

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa

namespace DualAbi

theorem no_type_hints {p : ssa.SsaProgram} {facts : opt.facts.Facts}
    {hints : Slice witness.FuncTypeWitness} {marked : opt.util.BitSet}
    (empty : hints.val = []) :
    opt.dualabi.dual_abi p facts hints marked = ok (alloc.vec.Vec.new _, p, facts, marked) := by
  have outside : ¬ (0#usize : Usize) < hints.len := by
    change ¬ 0 < hints.val.length
    simp [empty]
  unfold opt.dualabi.dual_abi opt.dualabi.dual_abi_loop
  rw [loop.eq_1]
  simp only [opt.dualabi.dual_abi_loop.body, ite_eq_right outside, bind_ok]

theorem WitnessSequence.unchanged_of_no_specs {p q : ssa.SsaProgram}
    {hints : Slice witness.FuncTypeWitness} {i : Nat}
    (scan : WitnessSequence hints p i q []) : q = p := by
  have unchanged {j after entries} (history : WitnessSequence hints p j after entries) :
      entries = [] → after = p := by
    induction history with
    | initial => intro; rfl
    | advance _ step ih =>
      cases step with
      | skip => exact ih
      | apply => simp
  exact unchanged scan rfl

theorem unchanged_of_no_specs {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {hints : Slice witness.FuncTypeWitness} {marked finalMarks : opt.util.BitSet}
    {specs : alloc.vec.Vec opt.dualabi.Spec}
    (ran : opt.dualabi.dual_abi p facts hints marked = ok (specs, q, updated, finalMarks))
    (noSpecs : specs.val = []) : q = p :=
  WitnessSequence.unchanged_of_no_specs (noSpecs ▸ production_sequence ran)

private theorem RedirectSequence.empty {specs : Slice opt.dualabi.Spec} {p q : ssa.SsaProgram}
    (seq : RedirectSequence specs p q) (empty : specs.val = []) : q = p := by
  cases seq with
  | initial => rfl
  | apply _ _ found _ => simp [empty] at found

theorem redirect_empty {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    {specs : Slice opt.dualabi.Spec} (empty : specs.val = [])
    (ran : opt.dualabi.redirect_all p facts specs = ok (q, next)) : q = p := by
  obtain ⟨_, _, _, _, seq⟩ := redirect_production_sequence ran
  exact seq.empty empty

end DualAbi

namespace Sroa

theorem PlanSequence.empty {plans : Slice witness.SroaReturnPlan} {callers : Callers}
    {p q : ssa.SsaProgram} {i : Usize} (seq : PlanSequence plans callers p i q)
    (empty : plans.val = []) : q = p := by
  induction seq with
  | initial => rfl
  | advance _ step _ ih =>
    cases step with
    | skip same => exact same.trans ih
    | apply found => simp [empty] at found

/-- Static source checks for applying tuple-return plans. An empty plan
takes the same production scan and needs no tuple representation checks. -/
structure DriverChecks (run out : opt.OptRun) (plan : witness.ProgramWitness)
    (external : Exports) : Prop where
  noSpecializations : out.specs.val = []
  sroa : plan.sroa_returns.val ≠ [] →
    PlanReady (PlanTargets plan.sroa_returns.deref) external run.p ∧
      FullPassSound.Gvn.FunctionIds run.p ∧ AllVerified run.p ∧
      ∀ {callers : Callers} {i : Usize} {p}, PlanSequence plan.sroa_returns.deref callers run.p i p →
        Room p.functions ∧ p.functions.val.length < 2 ^ 32

theorem no_specializations_of_empty_hints {run out : opt.OptRun} {plan : witness.ProgramWitness}
    (empty : plan.type_hints.val = []) (initial : run.specs.val = [])
    (ran : opt.opt_sroa_dualabi run plan = ok out) : out.specs.val = [] := by
  rcases Pipeline.sroa_dualabi_execution ran with rfl |
    ⟨_, _, _, _, _, _, _, _, ⟨_, _, abi⟩, installed⟩
  · exact initial
  · have result := ok_injective (abi.symm.trans (DualAbi.no_type_hints
      (by simpa only [BeamcProofs.Ssa.deref_val] using empty)))
    rw [installed]
    exact congrArg (fun tuple => tuple.1.val) result

end Sroa

namespace ScalarRounds

theorem end_round_empty_specs {before after : opt.OptRun} {round : U32}
    (empty : before.specs.val = []) (ran : opt.opt_end_round before round = ok after) :
    after.p = before.p ∧ after.specs = before.specs := by
  unfold opt.opt_end_round at ran
  obtain ⟨keep, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, result⟩, finished, saved⟩ := (bind_eq_ok _ _ _).mp ran
  cases ok_injective saved
  unfold opt.opt_end_round_skipping at finished
  obtain ⟨⟨redirected, facts⟩, redirect, finished⟩ := (bind_eq_ok _ _ _).mp finished
  have same := DualAbi.redirect_empty (by simpa only [BeamcProofs.Ssa.deref_val] using empty) redirect
  split at finished
  · obtain ⟨⟨_, _, _, _, _, _⟩, loopRun, saved⟩ := (bind_eq_ok _ _ _).mp finished
    cases ok_injective saved
    have outside : ¬ (0#usize : Usize) < before.specs.len := by
      change ¬ 0 < before.specs.val.length
      simp [empty]
    unfold opt.opt_end_round_skipping_loop at loopRun
    rw [loop.eq_1] at loopRun
    simp only [opt.opt_end_round_skipping_loop.body, ite_eq_right outside, bind_ok] at loopRun
    cases ok_injective loopRun
    exact ⟨same, rfl⟩
  · cases ok_injective finished
    exact ⟨same, rfl⟩

end ScalarRounds
end BeamcProofs.Opt.Extracted

namespace BeamcProofs.Opt.FullPassSound

open Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted

/-- Certify actually applied SROA plans. The ensuing Dual ABI scan may
visit hints, provided it installs no specialization. -/
theorem ProductionOptStage.ofOptSroaDualAbiStatic {contract : ProgramPassContract}
    {run out : opt.OptRun} {plan : witness.ProgramWitness} {external : Exports}
    {source target : Program} (ran : opt.opt_sroa_dualabi run plan = ok out)
    (before : CoreToFullSsa.program (funIndex := none) run.p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) out.p external = some target)
    (outside : Sroa.NoFunctionEntries external) (checked : Sroa.DriverChecks run out plan external) :
    ProductionOptStage contract source target ∧ out.specs.val = [] := by
  rcases Pipeline.sroa_dualabi_execution ran with rfl |
    ⟨_, _, mid, facts, marked, _, specs, sroa, ⟨updated, final, abi⟩, installed⟩
  · exact ⟨.ofIdentity contract (Option.some.inj (before.symm.trans after)), checked.noSpecializations⟩
  · have noSpecs := installed ▸ checked.noSpecializations
    have programSame : out.p = mid := DualAbi.unchanged_of_no_specs abi noSpecs
    refine ⟨?_, checked.noSpecializations⟩
    rw [programSame] at after
    by_cases empty : plan.sroa_returns.val = []
    · obtain ⟨_, _, _, seq⟩ := Sroa.production_sequence sroa
      have unchanged := seq.empty (by simpa only [BeamcProofs.Ssa.deref_val] using empty)
      rw [unchanged, before] at after
      exact .ofIdentity contract (Option.some.inj after)
    · obtain ⟨ready, ids, verified, room⟩ := checked.sroa empty
      exact .ofSroaVerified sroa before after ready ids verified outside room

end BeamcProofs.Opt.FullPassSound
