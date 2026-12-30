import BeamcProofs.Opt.Extracted.PipelineFunction
import BeamcProofs.Opt.Extracted.DualAbiRefinement
import BeamcProofs.Opt.Extracted.SpecretRefinement

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa
open ProgramSimulation (PairedReachable)

set_option maxHeartbeats 2000000 in
theorem spec_return_declined {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {worker : Usize}
    {st st' : opt.OptStats} (ran : opt.specret.spec_return p facts worker st = ok (none, q, next, st')) :
    q = p ∧ next = facts := by
  simp only [opt.specret.spec_return, lift, bind_ok] at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  split at ran
  · repeat first
    | (have impossible := congrArg Prod.fst (ok_injective ran); cases impossible)
    | (obtain ⟨value, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
       try first
         | (guard_hyp value : _ × _ × _; rcases value with ⟨_, _, _⟩)
         | (guard_hyp value : _ × _; rcases value with ⟨_, _⟩))
  · cases ok_injective ran
    exact ⟨rfl, rfl⟩

private theorem return_loop_refines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {st stats : opt.OptStats}
    {origin outOrigin : alloc.vec.Vec U32} {specs : alloc.vec.Vec opt.dualabi.Spec}
    {noSpec outNoSpec keep : opt.util.BitSet} {selected outSelected : alloc.vec.Vec Usize} {i : Usize}
    (run : opt.opt_end_round_skipping_loop p facts st origin specs noSpec keep selected i =
      ok (q, next, stats, outOrigin, outNoSpec, outSelected))
    (specReturn : ∀ {p q facts next worker result st st'},
      opt.specret.spec_return p facts worker st = ok (result, q, next, st') →
      Between runtime program initial p q) :
    Between runtime program initial p q := by
  unfold opt.opt_end_round_skipping_loop at run
  refine loop_partial _ (fun (current, _, _, _, _, _, _) =>
      Between runtime program initial p current)
    (fun (out, _, _, _, _, _) => Between runtime program initial p out)
    ?_ _ (refines_refl runtime _ _) _ run
  rintro ⟨current, _, _, _, _, _, _⟩ prior
  constructor
  · intro rows stop
    simp only [opt.opt_end_round_skipping_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      exact prior
  · rintro ⟨after, _, _, _, _, _, _⟩ advanced
    simp only [opt.opt_end_round_skipping_loop.body] at advanced
    split at advanced
    · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _, _, _, _, _⟩, chosen, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp advanced
      cases ok_injective saved
      split at chosen
      · cases ok_injective chosen
        exact prior
      · obtain ⟨⟨_, _, _⟩, applied, chosen⟩ := (bind_eq_ok _ _ _).mp chosen
        obtain ⟨⟨_, _, _, _⟩, _, saved⟩ := (bind_eq_ok _ _ _).mp chosen
        cases ok_injective saved
        exact prior.trans (specReturn applied)
    · cases ok_injective advanced

/-- The round epilogue always redirects calls. Only round zero can create
speculative return workers, and it respects the production keep mask. -/
theorem end_round_skipping_refines {World : Type} (runtime : Runtime World)
    {run out : opt.OptRun} {round : U32} {keep : opt.util.BitSet} {selected : alloc.vec.Vec Usize}
    (ran : opt.opt_end_round_skipping run round keep = ok (selected, out))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (redirect : ∀ {p q : ssa.SsaProgram} {caller spec boxed},
      DualAbi.CallerSequence caller spec boxed p.functions q.functions →
      Nonempty (DualAbi.Linked runtime (program p) (program q) (initial p) (initial q)))
    (specReturn : ∀ {p q worker result}, Specret.Production p q worker result →
      ∃ related : State World → State World → Prop,
        related (initial p) (initial q) ∧
        ∀ actual : Specret.Production p q worker result, ∀ s t,
          PairedReachable (step runtime (program p)) (step runtime (program q))
          (initial p) (initial q) s t →
          related s t → Specret.Site runtime (program p) (program q) actual related s t) :
    Between runtime program initial run.p out.p := by
  unfold opt.opt_end_round_skipping at ran
  obtain ⟨⟨middle, _⟩, redirected, ran⟩ := (bind_eq_ok _ _ _).mp ran
  have beforeReturns := DualAbi.redirect_semantic_refinement runtime redirected program initial redirect
  split at ran
  · obtain ⟨⟨_, _, _, _, _, _⟩, applied, saved⟩ := (bind_eq_ok _ _ _).mp ran
    cases ok_injective saved
    apply beforeReturns.trans (return_loop_refines runtime program initial applied ?_)
    intro p q facts next worker result st st' checked
    cases result with
    | none =>
      obtain ⟨rfl, _⟩ := spec_return_declined checked
      exact refines_refl runtime _ _
    | some id =>
      obtain ⟨edit⟩ := Specret.production checked
      obtain ⟨related, start, sites⟩ := specReturn edit
      exact Specret.semantic_refinement runtime checked _ _ _ _ related start sites
  · cases ok_injective ran
    exact beforeReturns

theorem end_round_refines {World : Type} (runtime : Runtime World)
    {run out : opt.OptRun} {round : U32} (ran : opt.opt_end_round run round = ok out)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (applyRound : ∀ {keep selected}, opt.util.BitSet.new 0#usize = ok keep →
      opt.opt_end_round_skipping run round keep = ok (selected, out) →
      Between runtime program initial run.p out.p) :
    Between runtime program initial run.p out.p := by
  unfold opt.opt_end_round at ran
  obtain ⟨_, empty, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, finished, saved⟩ := (bind_eq_ok _ _ _).mp ran
  cases ok_injective saved
  exact applyRound empty finished

end BeamcProofs.Opt.Extracted.Pipeline
