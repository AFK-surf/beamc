import BeamcProofs.Opt.Extracted.PipelineResult

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa

theorem fail_sets_flag (run : opt.OptRun) :
    opt.opt_fail run = ok { run with fell_back := true } :=
  rfl

theorem fold_done_preserves_program {run out : opt.OptRun}
    (ran : opt.opt_fold_done run = ok out) : out.p = run.p := by
  unfold opt.opt_fold_done at ran
  obtain ⟨_, _, next⟩ := (bind_eq_ok _ _ _).mp ran
  split at next
  · cases ok_injective next
    rfl
  · obtain ⟨_, _, tracked⟩ := (bind_eq_ok _ _ _).mp next
    obtain ⟨_, _, initialized⟩ := (bind_eq_ok _ _ _).mp tracked
    obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp initialized
    cases ok_injective saved
    rfl

theorem tco_done_preserves_program {run out : opt.OptRun}
    (ran : opt.opt_tco_done run = ok out) : out.p = run.p := by
  unfold opt.opt_tco_done at ran
  obtain ⟨skip, _, next⟩ := (bind_eq_ok _ _ _).mp ran
  split at next
  · cases ok_injective next
    rfl
  · obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp next
    cases ok_injective saved
    rfl

theorem prepare_rounds_preserves_program {run out : opt.OptRun}
    (ran : opt.opt_prepare_rounds run = ok out) : out.p = run.p := by
  unfold opt.opt_prepare_rounds at ran
  obtain ⟨_, _, newSet⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, decided⟩ := (bind_eq_ok _ _ _).mp newSet
  obtain ⟨_, _, next⟩ := (bind_eq_ok _ _ _).mp decided
  split at next
  · cases ok_injective next
    rfl
  · obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp next
    cases ok_injective saved
    rfl

/-- The two code projections agree when the production stage only changes optimizer state. -/
theorem same_program_refines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} (same : q = p) {external : Exports} {source target : Program}
    (sourceCode : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetCode : CoreToFullSsa.program (funIndex := none) q external = some target) (initial : State World) :
    ForwardRewrite.Refines runtime source target initial initial := by
  subst q
  rw [sourceCode] at targetCode
  cases targetCode
  exact refines_refl runtime source initial

end BeamcProofs.Opt.Extracted.Pipeline
