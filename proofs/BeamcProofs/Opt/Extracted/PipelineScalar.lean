import BeamcProofs.Opt.Extracted.PipelineFunction
import BeamcProofs.Opt.Extracted.SpecLoopRefinement

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa

/-- The executable-set reset and the local fixed point supply the facts for the
next real pass. Each code refinement receives its actual input and output. -/
theorem scalar_pre_refines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {i : Usize} {st stats : opt.OptStats}
    (run : opt.scalar_pre p facts i st = ok (q, next, stats))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (compare : ∀ {p q facts next n}, opt.fold.canon_cmps p i facts = ok (n, q, next) →
      Between runtime program initial p q)
    (fold : ∀ {p q facts next}, opt.fold.fold_function p i facts false = ok (q, next) →
      Between runtime program initial p q)
    (phis : ∀ {p q facts next n}, opt.sroa.sroa_phis p i facts = ok (n, q, next) →
      Between runtime program initial p q)
    (unbox : ∀ {p q facts next n}, opt.unbox.unbox p i facts = ok (n, q, next) →
      Between runtime program initial p q)
    (clean : CleanupLink runtime program initial) :
    Between runtime program initial p q := by
  unfold opt.scalar_pre at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _⟩, compared, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, folded, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selected, rfl⟩ := function_writeback read
  obtain ⟨⟨_, _⟩, cleaned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _⟩, replaced, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _⟩, unboxed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selected', rfl⟩ := function_writeback read
  obtain ⟨⟨_, _⟩, final, saved⟩ := (bind_eq_ok _ _ _).mp run
  cases ok_injective saved
  exact (compare compared).trans ((fold folded).trans ((clean selected ⟨_, _, cleaned⟩).trans
    ((phis replaced).trans ((unbox unboxed).trans (clean selected' ⟨_, _, final⟩)))))

theorem scalar_spec_refines {World : Type} (runtime : Runtime World)
    {run out : opt.OptRun} {i : Usize} (ran : opt.scalar_spec run i = ok out)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (prepare : ∀ {before prepared header facts next},
      SpecLoop.Preparation before prepared i header facts next →
      Between runtime program initial before prepared)
    (version : ∀ {prepared output header worker body preheader facts next}
      (edit : SpecLoop.Version prepared output i header worker body preheader facts next),
      Nonempty (SpecLoop.Linked runtime (program prepared) (program output)
        (initial prepared) (initial output) edit))
    (clean : CleanupLink runtime program initial) :
    Between runtime program initial run.p out.p := by
  unfold opt.scalar_spec at ran
  obtain ⟨⟨_, _, _⟩, speculated, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  have beforeCleanup :=
    SpecLoop.semantic_refinement runtime speculated program initial prepare version
  dsimp only at ran
  split at ran
  · cases ok_injective ran
    exact beforeCleanup
  · obtain ⟨⟨_, _⟩, read, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨selected, rfl⟩ := function_writeback read
    obtain ⟨⟨_, _⟩, cleaned, saved⟩ := (bind_eq_ok _ _ _).mp ran
    cases ok_injective saved
    exact beforeCleanup.trans (clean selected ⟨_, _, cleaned⟩)

theorem scalar_post_refines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {i : Usize} {st stats : opt.OptStats}
    (run : opt.scalar_post p facts i st = ok (q, next, stats))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (peephole : ∀ {p q facts next}, opt.fold.peephole p i facts = ok (q, next) →
      Between runtime program initial p q)
    (gvn : ∀ {p q n}, opt.gvn.gvn p i = ok (n, q) → Between runtime program initial p q)
    (licm : ∀ {p q facts next n}, opt.licm.licm p i facts = ok (n, q, next) →
      Between runtime program initial p q)
    (sink : ∀ {p f g n}, p.functions.val[i.val]? = some f →
      opt.sink.sink_boxes f = ok (n, g) →
      Between runtime program initial p (replaceFunction p i g))
    (clean : CleanupLink runtime program initial) :
    Between runtime program initial p q := by
  unfold opt.scalar_post at run
  obtain ⟨⟨_, _⟩, reduced, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, numbered, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selected, rfl⟩ := function_writeback read
  obtain ⟨⟨_, _⟩, cleaned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, movedProgram, _⟩, moved, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selected', rfl⟩ := function_writeback read
  obtain ⟨⟨cleanedFunction, _⟩, cleaned', run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selected'', rfl⟩ := function_writeback (p := replaceFunction movedProgram i cleanedFunction) read
  obtain ⟨⟨_, _⟩, sunk, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp run
  cases ok_injective saved
  exact (peephole reduced).trans ((gvn numbered).trans ((clean selected ⟨_, _, cleaned⟩).trans
    ((licm moved).trans ((clean selected' ⟨_, _, cleaned'⟩).trans (sink selected'' sunk)))))

end BeamcProofs.Opt.Extracted.Pipeline
