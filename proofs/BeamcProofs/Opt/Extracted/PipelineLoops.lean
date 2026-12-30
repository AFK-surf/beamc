import BeamcProofs.Opt.Extracted.PipelineFunction
import BeamcProofs.Opt.Extracted.PipelineInline

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa

abbrev RunResult :=
  alloc.vec.Vec String × alloc.vec.Vec ssa.SsaFunction ×
    alloc.vec.Vec (U32 × U32 × U32 × ssa.FuncId) × alloc.vec.Vec ssa.LitNode ×
    alloc.vec.Vec ssa.FuncId × alloc.vec.Vec ssa.SsaRecordDef × opt.facts.Facts ×
    opt.OptStats × alloc.vec.Vec U32 × opt.util.BitSet × alloc.vec.Vec opt.inline.InlineKey ×
    alloc.vec.Vec opt.dualabi.Spec × opt.util.BitSet × Bool × Bool

def resultProgram : RunResult → ssa.SsaProgram
  | (atoms, functions, exports, literals, onLoad, records, _, _, _, _, _, _, _, _, _) =>
    ⟨atoms, functions, exports, literals, onLoad, records⟩

private theorem fold_loop_refines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    {run : opt.OptRun} {i : Usize} {rows : RunResult}
    (ran : opt.opt_fold_loop run i = ok rows)
    (fold : ∀ {p q facts next index}, (∃ st st', opt.fold_one p facts index st = ok (q, next, st')) →
      Between runtime program initial p q) :
    Between runtime program initial run.p (resultProgram rows) := by
  unfold opt.opt_fold_loop at ran
  refine loop_partial _ (fun (current, _) => Between runtime program initial run.p current.p)
    (fun out => Between runtime program initial run.p (resultProgram out))
    ?_ _ (refines_refl runtime _ _) _ ran
  rintro ⟨current, index⟩ prior
  constructor
  · intro out stop
    simp only [opt.opt_fold_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      exact prior
  · rintro ⟨_, _⟩ advanced
    simp only [opt.opt_fold_loop.body] at advanced
    split at advanced
    · obtain ⟨⟨_, _, _⟩, folded, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp advanced
      cases ok_injective saved
      exact prior.trans (fold ⟨_, _, folded⟩)
    · cases ok_injective advanced

theorem fold_refines {World : Type} (runtime : Runtime World)
    {run out : opt.OptRun} (ran : opt.opt_fold run = ok out)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (fold : ∀ {p q facts next i}, opt.fold.fold_function p i facts true = ok (q, next) →
      Between runtime program initial p q)
    (clean : CleanupLink runtime program initial) :
    Between runtime program initial run.p out.p := by
  unfold opt.opt_fold at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  split at ran
  · cases ok_injective ran
    exact refines_refl runtime _ _
  · obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, loopRun, done⟩ :=
      (bind_eq_ok _ _ _).mp ran
    rw [fold_done_preserves_program done]
    exact fold_loop_refines runtime program initial loopRun
      (fun pass => fold_one_refines runtime pass program initial fold clean)

private theorem tco_loop_refines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    {run : opt.OptRun} {i : Usize} {rows : RunResult}
    (ran : opt.opt_inline_tco_loop run i = ok rows)
    (tco : ∀ {p q facts next index stats more},
      opt.tco_one p facts index stats = ok (q, next, more) →
      Between runtime program initial p q) :
    Between runtime program initial run.p (resultProgram rows) := by
  unfold opt.opt_inline_tco_loop at ran
  refine loop_partial _ (fun (current, _) => Between runtime program initial run.p current.p)
    (fun out => Between runtime program initial run.p (resultProgram out))
    ?_ _ (refines_refl runtime _ _) _ ran
  rintro ⟨current, index⟩ prior
  constructor
  · intro out stop
    simp only [opt.opt_inline_tco_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      exact prior
  · rintro ⟨_, _⟩ advanced
    simp only [opt.opt_inline_tco_loop.body] at advanced
    split at advanced
    · obtain ⟨⟨_, _, _⟩, rewritten, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp advanced
      cases ok_injective saved
      exact prior.trans (tco rewritten)
    · cases ok_injective advanced

theorem inline_tco_refines {World : Type} (runtime : Runtime World)
    {run out : opt.OptRun} (ran : opt.opt_inline_tco run = ok out)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (inlined : ∀ {before after}, opt.opt_inline before = ok after →
      Between runtime program initial before.p after.p)
    (resume : ∀ {p f g i n}, p.functions.val[i.val]? = some f →
      opt.bsm.resume_known_starts f = ok (n, g) →
      Between runtime program initial p (replaceFunction p i g))
    (tco : ∀ {p q facts next index n}, opt.tco.tco p index facts = ok (n, q, next) →
      Between runtime program initial p q)
    (hoist : ∀ {p f g i facts next n}, p.functions.val[i.val]? = some f →
      opt.bsm.hoist_starts f facts i = ok (n, g, next) →
      Between runtime program initial p (replaceFunction p i g))
    (clean : CleanupLink runtime program initial) :
    Between runtime program initial run.p out.p := by
  unfold opt.opt_inline_tco at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  split at ran
  · cases ok_injective ran
    exact refines_refl runtime _ _
  · obtain ⟨_, inlineRun, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, loopRun, done⟩ :=
      (bind_eq_ok _ _ _).mp ran
    rw [tco_done_preserves_program done]
    exact (inlined inlineRun).trans (tco_loop_refines runtime program initial loopRun
      (fun pass => tco_one_refines runtime pass program initial resume tco hoist clean))

end BeamcProofs.Opt.Extracted.Pipeline
