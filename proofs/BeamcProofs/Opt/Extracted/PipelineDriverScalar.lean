import BeamcProofs.Opt.Extracted.PipelineLoops

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa

/-- Refinements for the rows of the sequential scalar schedule. The speculation
step is used only during round one, exactly where the Rust driver invokes it. -/
structure ScalarStageRefinements {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World) : Prop where
  pre : ∀ {p q facts next i stats nextStats},
    opt.scalar_pre p facts i stats = ok (q, next, nextStats) →
    Between runtime program initial p q
  speculate : ∀ {p q i}, opt.scalar_spec p i = ok q →
    Between runtime program initial p.p q.p
  post : ∀ {p q facts next i stats nextStats},
    opt.scalar_post p facts i stats = ok (q, next, nextStats) →
    Between runtime program initial p q
  endRound : ∀ {p q round}, opt.opt_end_round p round = ok q →
    Between runtime program initial p.p q.p

private theorem scalar_loop_refines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (stages : ScalarStageRefinements runtime program initial)
    {run : opt.OptRun} {round : U32} {i : Usize} {rows : RunResult}
    (ran : opt.scalar_round_loop run round i = ok rows) :
    Between runtime program initial run.p (resultProgram rows) := by
  unfold opt.scalar_round_loop at ran
  refine loop_partial _ (fun (current, _) => Between runtime program initial run.p current.p)
    (fun out => Between runtime program initial run.p (resultProgram out))
    ?_ _ (refines_refl runtime _ _) _ ran
  rintro ⟨current, index⟩ prior
  constructor
  · intro out stop
    simp only [opt.scalar_round_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      exact prior
  · rintro ⟨_, _⟩ advanced
    simp only [opt.scalar_round_loop.body] at advanced
    split at advanced
    · obtain ⟨⟨prepared, _, _⟩, pre, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨speculated, spec, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _, _⟩, post, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp advanced
      have middle : Between runtime program initial prepared speculated.p := by
        split at spec
        · exact stages.speculate spec
        · cases ok_injective spec
          exact refines_refl runtime _ _
      cases ok_injective saved
      exact prior.trans ((stages.pre pre).trans (middle.trans (stages.post post)))
    · cases ok_injective advanced

theorem scalar_round_refines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (stages : ScalarStageRefinements runtime program initial)
    {run out : opt.OptRun} {round : U32} (ran : opt.scalar_round run round = ok out) :
    Between runtime program initial run.p out.p := by
  unfold opt.scalar_round at ran
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, loopRun, last⟩ :=
    (bind_eq_ok _ _ _).mp ran
  exact (scalar_loop_refines runtime program initial stages loopRun).trans (stages.endRound last)

theorem scalar_rounds_refine {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (stages : ScalarStageRefinements runtime program initial)
    {run out : opt.OptRun} {round : U32}
    (ran : opt.optimize_program_with_verify_loop run round = ok out) :
    Between runtime program initial run.p out.p := by
  unfold opt.optimize_program_with_verify_loop at ran
  refine loop_partial _ (fun (current, _) => Between runtime program initial run.p current.p)
    (fun out => Between runtime program initial run.p out.p)
    ?_ _ (refines_refl runtime _ _) _ ran
  rintro ⟨current, index⟩ prior
  constructor
  · intro out stop
    simp only [opt.optimize_program_with_verify_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      exact prior
  · rintro ⟨_, _⟩ advanced
    simp only [opt.optimize_program_with_verify_loop.body] at advanced
    split at advanced
    · obtain ⟨_, step, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp advanced
      cases ok_injective saved
      exact prior.trans (scalar_round_refines runtime program initial stages step)
    · cases ok_injective advanced

end BeamcProofs.Opt.Extracted.Pipeline
