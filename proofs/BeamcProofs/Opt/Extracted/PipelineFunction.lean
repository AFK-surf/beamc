import BeamcProofs.Opt.Extracted.PipelineMetadata
import BeamcProofs.Opt.Extracted.ValidatedSteps

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Spec FullMachine FullSsa
open ForwardRewrite (Refines)

abbrev Between {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (p q : ssa.SsaProgram) : Prop :=
  Refines runtime (program p) (program q) (initial p) (initial q)

/-- A failed run needs no refinement of its discarded program. A returned
optimized program uses the refinement already established for the run. -/
theorem result_refines {World : Type} (runtime : Runtime World)
    {run : opt.OptRun} {original output : ssa.SsaProgram} {valid : Bool} {stats : opt.OptStats}
    (result : opt.opt_result run original valid = ok (output, stats))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (kept : run.empty = true ∨ (run.fell_back = false ∧ valid = true) →
      Between runtime program initial original run.p) :
    Between runtime program initial original output := by
  cases empty : run.empty
  · cases failed : run.fell_back
    · cases valid
      · rw [result_fallback run original false empty (.inr rfl)] at result
        cases ok_injective result
        exact refines_refl runtime _ _
      · rw [result_valid run original failed] at result
        cases ok_injective result
        exact kept (.inr ⟨failed, rfl⟩)
    · rw [result_fallback run original valid empty (.inl failed)] at result
      cases ok_injective result
      exact refines_refl runtime _ _
  · rw [result_empty run original valid empty] at result
    cases ok_injective result
    exact kept (.inl empty)

def replaceFunction (p : ssa.SsaProgram) (i : Usize) (f : ssa.SsaFunction) : ssa.SsaProgram :=
  { p with functions := p.functions.set i f }

theorem function_writeback {p : ssa.SsaProgram} {i : Usize} {f : ssa.SsaFunction}
    {write : ssa.SsaFunction → alloc.vec.Vec ssa.SsaFunction}
    (read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) p.functions i =
      ok (f, write)) :
    p.functions.val[i.val]? = some f ∧
      write = p.functions.set i := by
  obtain ⟨bound, row, rfl⟩ := vidx_mut_ok _ _ _ _ read
  exact ⟨(List.getElem?_eq_getElem bound).trans (congrArg some row.symm), rfl⟩

/-- The cleanup contract for the surrounding program puts the real rewritten
function back in the slot selected by the driver. -/
abbrev CleanupLink {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World) : Prop :=
  ∀ {p i f g}, p.functions.val[i.val]? = some f →
    BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo f g →
    Between runtime program initial p (replaceFunction p i g)

theorem fold_one_refines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {i : Usize}
    (run : ∃ st st', opt.fold_one p facts i st = ok (q, next, st'))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (fold : ∀ {p q facts next}, opt.fold.fold_function p i facts true = ok (q, next) →
      Between runtime program initial p q)
    (clean : CleanupLink runtime program initial) :
    Between runtime program initial p q := by
  obtain ⟨st, st', run⟩ := run
  unfold opt.fold_one at run
  obtain ⟨⟨_, _⟩, folded, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, put⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, cleaned, saved⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selected, rfl⟩ := function_writeback read
  cases ok_injective saved
  exact (fold folded).trans (clean selected ⟨_, _, cleaned⟩)

theorem tco_one_refines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {i : Usize} {st stats : opt.OptStats}
    (run : opt.tco_one p facts i st = ok (q, next, stats))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (resume : ∀ {p f g n}, p.functions.val[i.val]? = some f →
      opt.bsm.resume_known_starts f = ok (n, g) →
      Between runtime program initial p (replaceFunction p i g))
    (tco : ∀ {p q facts next n}, opt.tco.tco p i facts = ok (n, q, next) →
      Between runtime program initial p q)
    (hoist : ∀ {p f g facts next n}, p.functions.val[i.val]? = some f →
      opt.bsm.hoist_starts f facts i = ok (n, g, next) →
      Between runtime program initial p (replaceFunction p i g))
    (clean : CleanupLink runtime program initial) :
    Between runtime program initial p q := by
  unfold opt.tco_one at run
  obtain ⟨⟨_, _⟩, readResume, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, resumedFunction⟩, resumed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selectedResume, rfl⟩ := function_writeback readResume
  obtain ⟨⟨_, middle, _⟩, tail, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, put⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨count, movedFunction, _⟩, moved, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selected, rfl⟩ := function_writeback read
  have resumeStep : Between runtime program initial p (replaceFunction p i resumedFunction) :=
    resume selectedResume resumed
  have beforeCleanup := resumeStep.trans ((tco tail).trans (hoist selected moved))
  change (if count > 0#u32 then _ else _) = ok (q, next, stats) at run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, put⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, cleaned, saved⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨selected, rfl⟩ := function_writeback (p := replaceFunction middle i movedFunction) read
    cases ok_injective saved
    exact beforeCleanup.trans (clean selected ⟨_, _, cleaned⟩)
  · cases ok_injective run
    exact beforeCleanup

end BeamcProofs.Opt.Extracted.Pipeline
