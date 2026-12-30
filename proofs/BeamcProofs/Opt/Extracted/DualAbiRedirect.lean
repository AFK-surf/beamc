import BeamcProofs.Opt.Extracted.DualAbi

namespace BeamcProofs.Opt.Extracted.DualAbi

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

/-- The outer redirection scan considers each caller against its recorded
callee list. Each edit excludes the specialization of that wrapper itself. -/
inductive RedirectSequence (specs : Slice opt.dualabi.Spec) (source : ssa.SsaProgram) :
    ssa.SsaProgram → Prop where
  | initial : RedirectSequence specs source source
  | apply {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts} {caller self selected : Usize}
      {spec : opt.dualabi.Spec} : RedirectSequence specs source p →
      selected ≠ self → specs.val[selected.val]? = some spec →
      opt.dualabi.redirect_calls p facts caller spec = ok (q, updated) →
      RedirectSequence specs source q

private theorem redirect_caller {specs : Slice opt.dualabi.Spec} {source p q : ssa.SsaProgram}
    {facts updated : opt.facts.Facts} {caller self : Usize} {list : Slice U32}
    (prior : RedirectSequence specs source p)
    (run : opt.dualabi.redirect_all_loop0_loop0 p facts specs caller self list 0#usize = ok (q, updated)) :
    RedirectSequence specs source q := by
  unfold opt.dualabi.redirect_all_loop0_loop0 at run
  refine loop_partial _ (fun (cur, _, _) => RedirectSequence specs source cur)
    (fun (cur, _) => RedirectSequence specs source cur) ?_ _ prior _ run
  rintro ⟨cur, known, index⟩ covered
  constructor
  · intro out stop
    simp only [opt.dualabi.redirect_all_loop0_loop0.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact covered
  · rintro ⟨next, _, _⟩ action
    rcases redirect_iteration_selected action with ⟨rfl, _⟩ | ⟨_, _, distinct, row, rewritten⟩
    · exact covered
    · exact .apply covered distinct row rewritten

private theorem redirect_callers {specs : Slice opt.dualabi.Spec} {p q : ssa.SsaProgram}
    {facts updated : opt.facts.Facts} {index : alloc.vec.Vec Usize} {callers : alloc.vec.Vec (alloc.vec.Vec U32)}
    (run : opt.dualabi.redirect_all_loop0 p facts specs index callers p.functions.len 0#usize = ok (q, updated)) :
    RedirectSequence specs p q := by
  unfold opt.dualabi.redirect_all_loop0 at run
  refine loop_partial _ (fun (cur, _, _) => RedirectSequence specs p cur)
    (fun (cur, _) => RedirectSequence specs p cur) ?_ _ .initial _ run
  rintro ⟨cur, known, caller⟩ covered
  constructor
  · intro out stop
    simp only [opt.dualabi.redirect_all_loop0.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact covered
  · rintro ⟨next, _, _⟩ action
    simp only [opt.dualabi.redirect_all_loop0.body] at action
    split at action
    · obtain ⟨_, _, action⟩ := (bind_eq_ok _ _ _).mp action
      obtain ⟨_, _, action⟩ := (bind_eq_ok _ _ _).mp action
      obtain ⟨⟨_, _⟩, redirect, action⟩ := (bind_eq_ok _ _ _).mp action
      obtain ⟨_, _, action⟩ := (bind_eq_ok _ _ _).mp action
      cases Result.ok_injective action
      exact redirect_caller covered redirect
    · cases Result.ok_injective action

/-- The public batched call-site pass uses the real wrapper index and
caller table, with redirections chained in production iteration order. -/
theorem redirect_production_sequence {specs : Slice opt.dualabi.Spec} {p q : ssa.SsaProgram}
    {facts updated : opt.facts.Facts} (run : opt.dualabi.redirect_all p facts specs = ok (q, updated)) :
    ∃ index callers, opt.dualabi.spec_by_wrapper p.functions.len specs = ok index ∧
      opt.dualabi.wrapper_callers p index.deref = ok callers ∧ RedirectSequence specs p q := by
  simp only [opt.dualabi.redirect_all] at run
  obtain ⟨index, collected, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨callers, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
  exact ⟨index, callers, collected, scanned, redirect_callers run⟩

end BeamcProofs.Opt.Extracted.DualAbi
