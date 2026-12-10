import BeamcProofs.Opt.Extracted.PipelineDriverBoundary

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (vidx_ok add1_ok bind_eq_ok)

theorem begin_checks {p : ssa.SsaProgram} {plan : witness.ProgramWitness} {run : opt.OptRun}
    (began : opt.opt_begin p plan = ok (.Ok run)) :
    opt.wf.check_program p = ok (.Ok ()) ∧
      ∃ facts, opt.facts.check p plan.value_facts.deref = ok facts ∧
        opt.opt_begin_with_facts p plan facts = ok run := by
  unfold opt.opt_begin at began
  obtain ⟨checked, structural, began⟩ := (bind_eq_ok _ _ _).mp began
  cases checked with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at began
  | Ok accepted =>
    cases accepted
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at began
    obtain ⟨started, began, saved⟩ := (bind_eq_ok _ _ _).mp began
    cases ok_injective saved
    exact ⟨structural, (bind_eq_ok _ _ _).mp began⟩

theorem optimize_program_with_stats_checks {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {stats : opt.OptStats} (ran : opt.optimize_program_with_stats p plan = ok (.Ok (q, stats))) :
    opt.wf.check_program p = ok (.Ok ()) ∧
      ∃ facts, opt.facts.check p plan.value_facts.deref = ok facts := by
  unfold opt.optimize_program_with_stats opt.optimize_program_with_verify at ran
  obtain ⟨started, began, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases started with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at ran
  | Ok run =>
    obtain ⟨structural, facts, checked, _⟩ := begin_checks began
    exact ⟨structural, facts, checked⟩

theorem optimize_program_checks {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (.Ok q)) :
    opt.wf.check_program p = ok (.Ok ()) ∧
      ∃ facts, opt.facts.check p plan.value_facts.deref = ok facts := by
  unfold opt.optimize_program at ran
  obtain ⟨checked, withStats, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases checked with
  | Err err => cases ok_injective ran
  | Ok pair =>
    obtain ⟨_, _⟩ := pair
    exact optimize_program_with_stats_checks withStats

/-- The successful whole-program verifier covers every stored function. -/
theorem verify_all_function {p : ssa.SsaProgram} (verified : opt.verify_all p = ok true)
    {i : Usize} {f : ssa.SsaFunction} (stored : p.functions.val[i.val]? = some f) :
    ssa.verify.verify_code f = ok 0#u8 := by
  unfold opt.verify_all opt.verify_all_loop at verified
  let verifiedBefore (position : Bool × Usize) : Prop :=
    position.1 = true → ∀ k : Usize, k.val < position.2.val →
      ∀ g, p.functions.val[k.val]? = some g → ssa.verify.verify_code g = ok 0#u8
  have empty : verifiedBefore (true, 0#usize) := by
    intro _ k inside
    change k.val < 0 at inside
    exact (Nat.not_lt_zero _ inside).elim
  have checked := loop_partial _ verifiedBefore
    (fun good => good = true → ∀ k : Usize, ∀ g, p.functions.val[k.val]? = some g →
      ssa.verify.verify_code g = ok 0#u8)
    ?_ _ empty _ verified
  · exact checked rfl i f stored
  · rintro ⟨good, cursor⟩ covered
    constructor
    · intro result stopped
      simp only [opt.verify_all_loop.body] at stopped
      split at stopped
      · obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
        obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
        obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
        obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
        cases ok_injective stopped
      · rename_i outside
        cases ok_injective stopped
        intro valid k g found
        have bound := (List.getElem?_eq_some_iff.mp found).1
        have endBound : p.functions.val.length ≤ cursor.val := by simpa using outside
        exact covered valid k (show k.val < cursor.val by omega) g found
    · rintro ⟨good', next⟩ progressed
      intro valid k inside g found
      change k.val < next.val at inside
      simp only [opt.verify_all_loop.body] at progressed
      split at progressed
      · obtain ⟨actual, read, progressed⟩ := (bind_eq_ok _ _ _).mp progressed
        obtain ⟨code, verified, progressed⟩ := (bind_eq_ok _ _ _).mp progressed
        by_cases correct : code = ssa.verify.VERIFY_OK
        · have noError : (code != ssa.verify.VERIFY_OK) = false := by simp [correct]
          simp only [noError, Bool.false_eq_true, ite_false, bind_ok] at progressed
          obtain ⟨next', advance, progressed⟩ := (bind_eq_ok _ _ _).mp progressed
          cases ok_injective progressed
          have nextIndex := add1_ok _ _ advance
          by_cases earlier : k.val < cursor.val
          · exact covered valid k earlier g found
          · have same : k = cursor := UScalar.eq_of_val_eq (by omega)
            subst k
            obtain ⟨inRange, atIndex⟩ := vidx_ok _ _ _ read
            rw [List.getElem?_eq_getElem inRange, ← atIndex] at found
            cases Option.some.inj found
            simpa only [correct, ssa.verify.VERIFY_OK] using verified
        · have error : (code != ssa.verify.VERIFY_OK) = true := by simp [correct]
          simp only [error, ite_true, bind_ok] at progressed
          obtain ⟨_, _, progressed⟩ := (bind_eq_ok _ _ _).mp progressed
          cases ok_injective progressed
          cases valid
      · cases ok_injective progressed

end BeamcProofs.Opt.Extracted.Pipeline
