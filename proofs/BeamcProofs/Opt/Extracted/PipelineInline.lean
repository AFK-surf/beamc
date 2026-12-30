import BeamcProofs.Opt.Extracted.PipelineMetadata
import BeamcProofs.Opt.Extracted.InlineRefinement

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa
open ForwardRewrite (Refines)
open ProgramSimulation (PairedReachable)

set_option maxHeartbeats 2500000 in
theorem inline_declined {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {key : opt.inline.InlineKey} (ran : opt.inline.inline_site p facts key = ok (false, q, updated)) :
    q = p ∧ updated = facts := by
  simp only [opt.inline.inline_site, lift, bind_ok] at ran
  obtain ⟨located, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  rcases located with _ | ⟨_, _⟩
  · cases ok_injective ran
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    split at ran
    · cases ok_injective ran
      exact ⟨rfl, rfl⟩
    · split at ran
      · obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
        split at ran
        · cases ok_injective ran
          exact ⟨rfl, rfl⟩
        · obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
          obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
          obtain ⟨instr, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
          cases instr <;> try (cases ok_injective ran; exact ⟨rfl, rfl⟩)
          simp only [bind_eq_ok] at ran
          obtain ⟨_, _, _, _, ⟨_, _, _⟩, _, ran⟩ := ran
          obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
          obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
          split at ran <;>
            repeat first
              | (have impossible := congrArg Prod.fst (ok_injective ran); cases impossible)
              | (obtain ⟨value, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
                 try (guard_hyp value : _ × _; rcases value with ⟨_, _⟩))
      · obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
        obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
        obtain ⟨instr, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
        cases instr <;> try (cases ok_injective ran; exact ⟨rfl, rfl⟩)
        simp only [bind_eq_ok] at ran
        obtain ⟨_, _, _, _, ⟨_, _, _⟩, _, ran⟩ := ran
        obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
        obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
        split at ran <;>
          repeat first
            | (have impossible := congrArg Prod.fst (ok_injective ran); cases impossible)
            | (obtain ⟨value, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
               try (guard_hyp value : _ × _; rcases value with ⟨_, _⟩))

/-- A successful edit needs the existing inlining link at the current program
and call site. A declined key preserves the exact current program and facts. -/
theorem inline_refines {World : Type} (runtime : Runtime World)
    {run out : opt.OptRun} (ran : opt.opt_inline run = ok out)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (covered : ∀ {p q facts next key}, InlineSite.Production p q facts next key →
      ∃ related : State World → State World → Prop,
        related (initial p) (initial q) ∧
        ∀ (edit : InlineSite.Production p q facts next key) s t,
          PairedReachable (step runtime (program p)) (step runtime (program q))
            (initial p) (initial q) s t →
          related s t → InlineRefinement.Site runtime (program p) (program q) edit related s t) :
    Refines runtime (program run.p) (program out.p) (initial run.p) (initial out.p) := by
  unfold opt.opt_inline at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  split at ran
  · cases ok_injective ran
    exact refines_refl runtime _ _
  · obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, loopRun, saved⟩ := (bind_eq_ok _ _ _).mp ran
    cases ok_injective saved
    unfold opt.opt_inline_loop at loopRun
    refine loop_partial _ (fun (current, _) =>
      Refines runtime (program run.p) (program current.p) (initial run.p) (initial current.p))
      (fun (p, _, _, _, _, _, _, _, _, _) =>
        Refines runtime (program run.p) (program p) (initial run.p) (initial p))
      ?_ _ (refines_refl runtime _ _) _ loopRun
    rintro ⟨current, index⟩ prior
    constructor
    · intro rows stop
      simp only [opt.opt_inline_loop.body] at stop
      split at stop
      · simp [bind_eq_ok] at stop
      · cases ok_injective stop
        exact prior
    · rintro ⟨next, i⟩ advanced
      simp only [opt.opt_inline_loop.body] at advanced
      split at advanced
      · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨⟨changed, q, facts⟩, edited, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp advanced
        cases ok_injective saved
        cases changed
        · obtain ⟨rfl, _⟩ := inline_declined edited
          exact prior
        · obtain ⟨edit⟩ := InlineSite.production edited
          obtain ⟨related, start, sites⟩ := covered edit
          exact prior.trans (InlineRefinement.semantic_refinement runtime edited
            _ _ _ _ related start sites)
      · cases ok_injective advanced

end BeamcProofs.Opt.Extracted.Pipeline
