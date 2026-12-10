import BeamcProofs.Opt.Extracted.PipelineMetadata
import BeamcProofs.Opt.Extracted.EscapeRefinement

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa
open ForwardRewrite (Refines)

/-- Every stage-boundary cleanup (`cleanup_then_schedule`) includes both dead-code sweeps and
the adjacent arithmetic scheduler that follows the cleanup. Its scheduling proof must preserve side
exits and their register reads in the surrounding function context. -/
theorem cleanup_refines {World : Type} (runtime : Runtime World)
    {input output : ssa.SsaFunction} (run : opt.rewrite.cleanup_then_schedule input = ok output)
    (program : ssa.SsaFunction → Program) (initial : ssa.SsaFunction → State World)
    (unreachable : ∀ {f g}, opt.rewrite.remove_unreachable f = ok g →
      Refines runtime (program f) (program g) (initial f) (initial g))
    (merge : ∀ {f g n}, opt.rewrite.merge_blocks f = ok (n, g) →
      Refines runtime (program f) (program g) (initial f) (initial g))
    (dce : ∀ {f g}, opt.rewrite.dce f = ok g →
      Refines runtime (program f) (program g) (initial f) (initial g))
    (schedule : ∀ {f g n}, opt.rewrite.schedule_coalesce_adjacent_arith f = ok (n, g) →
      Refines runtime (program f) (program g) (initial f) (initial g)) :
    Refines runtime (program input) (program output) (initial input) (initial output) := by
  unfold opt.rewrite.cleanup_then_schedule at run
  obtain ⟨_, cleaned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, scheduled, saved⟩ := (bind_eq_ok _ _ _).mp run
  cases ok_injective saved
  unfold opt.rewrite.cleanup at cleaned
  obtain ⟨_, first, run⟩ := (bind_eq_ok _ _ _).mp cleaned
  obtain ⟨⟨_, _⟩, joined, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, second, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, sweep, finalSweep⟩ := (bind_eq_ok _ _ _).mp run
  exact (unreachable first).trans ((merge joined).trans ((unreachable second).trans
    ((dce sweep).trans ((dce finalSweep).trans (schedule scheduled)))))

theorem finish_one_stages {input output : ssa.SsaFunction}
    (run : opt.finish_one input = ok output) :
    ∃ cleaned forwarded count,
      opt.rewrite.cleanup_then_schedule input = ok cleaned ∧
      opt.rewrite.forward_single_pred_params cleaned = ok (count, forwarded) ∧
      opt.rewrite.cleanup_then_schedule forwarded = ok output := by
  unfold opt.finish_one at run
  obtain ⟨cleaned, first, next⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨count, forwarded⟩, middle, last⟩ := (bind_eq_ok _ _ _).mp next
  exact ⟨cleaned, forwarded, count, first, middle, last⟩

/-- The function context connects each intermediate function to its whole-program
image. The stage-boundary cleanup (`cleanup_then_schedule`) has a separate link since it
also runs arithmetic scheduling. -/
theorem finish_one_refines {World : Type} (runtime : Runtime World)
    {input output : ssa.SsaFunction} (run : opt.finish_one input = ok output)
    (program : ssa.SsaFunction → Program) (initial : ssa.SsaFunction → State World)
    (cleanup : ∀ {f g}, opt.rewrite.cleanup_then_schedule f = ok g →
      Refines runtime (program f) (program g) (initial f) (initial g))
    (forward : ∀ {f g forwarded unrolled n u r},
      ForwardRewrite.Forwarding f forwarded n →
      opt.spec.unroll_counted forwarded = ok (u, unrolled) →
      opt.rewrite.remat_consts unrolled = ok (r, g) →
      Refines runtime (program f) (program forwarded) (initial f) (initial forwarded) ∧
      Refines runtime (program forwarded) (program unrolled) (initial forwarded) (initial unrolled) ∧
      Refines runtime (program unrolled) (program g) (initial unrolled) (initial g)) :
    Refines runtime (program input) (program output) (initial input) (initial output) := by
  obtain ⟨cleaned, forwarded, _, first, middle, last⟩ := finish_one_stages run
  have pass := ForwardRewrite.semantic_refinement runtime middle (program cleaned)
    (program forwarded) (initial cleaned) (initial forwarded) (fun {_ _ _ _ _} a b c =>
      ⟨_, _, _, _, forward a b c⟩)
  exact (cleanup first).trans (pass.trans (cleanup last))

/-- The production driver sanitizes flags in the actual program and records the
count. The sanitizer's ownership contract is inherited from its certificate. -/
theorem finish_flags_refines {before after : opt.OptRun} {plan : witness.ProgramWitness}
    (run : opt.opt_finish_flags before plan = ok after) :
    EscapeFlags.RefinesOnProjection before.p after.p := by
  unfold opt.opt_finish_flags at run
  obtain ⟨_, _, next⟩ := (bind_eq_ok _ _ _).mp run
  split at next
  · cases ok_injective next
    intro external source target first last World runtime initial
    exact same_program_refines runtime rfl first last initial
  · obtain ⟨⟨_, _⟩, sanitized, saved⟩ := (bind_eq_ok _ _ _).mp next
    cases ok_injective saved
    exact EscapeFlags.sanitize_flags_refines sanitized

end BeamcProofs.Opt.Extracted.Pipeline
