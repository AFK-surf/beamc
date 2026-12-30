import BeamcProofs.Opt.Extracted.PipelineDriver
import BeamcProofs.Opt.Extracted.PipelineRound
import BeamcProofs.Opt.Extracted.PipelineScalar
import BeamcProofs.Opt.Extracted.PipelineSroa
import BeamcProofs.Opt.Extracted.ValidatedSteps

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open ProgramSimulation (PairedReachable)

/-- The semantic obligations already used by the stage proofs, expressed with
one whole-program interpretation and its initial states. -/
structure PassRefinements {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World) : Prop where
  projection : ∀ {p q}, EscapeFlags.RefinesOnProjection p q →
    Between runtime program initial p q
  cleanup : CleanupLink runtime program initial
  fold : ∀ {p q facts next i aggressive},
    opt.fold.fold_function p i facts aggressive = ok (q, next) →
    Between runtime program initial p q
  inlineSite : ∀ {p q facts next key}, InlineSite.Production p q facts next key →
    ∃ related : State World → State World → Prop,
      related (initial p) (initial q) ∧
      ∀ (edit : InlineSite.Production p q facts next key) s t,
        PairedReachable (step runtime (program p)) (step runtime (program q))
          (initial p) (initial q) s t →
        related s t → InlineRefinement.Site runtime (program p) (program q) edit related s t
  resume : ∀ {p f g i n}, p.functions.val[i.val]? = some f →
    opt.bsm.resume_known_starts f = ok (n, g) →
    Between runtime program initial p (replaceFunction p i g)
  tco : ∀ {p q facts next i n}, opt.tco.tco p i facts = ok (n, q, next) →
    Between runtime program initial p q
  hoist : ∀ {p f g i facts next n}, p.functions.val[i.val]? = some f →
    opt.bsm.hoist_starts f facts i = ok (n, g, next) →
    Between runtime program initial p (replaceFunction p i g)
  sroa : ∀ {p q i arity} (edit : Sroa.AppliedOne p q i arity),
    Nonempty (Sroa.ApplicationLink runtime (program p) (program q) (initial p) (initial q) edit)
  dualAbi : ∀ {p q known w wid}, opt.dualabi.valid p known w = ok true →
    DualAbi.Specialized p q (UScalar.cast .Usize w.func) wid w.param_types.deref w.ret_types.deref →
    Nonempty (DualAbi.Linked runtime (program p) (program q) (initial p) (initial q))
  compare : ∀ {p q facts next i n}, opt.fold.canon_cmps p i facts = ok (n, q, next) →
    Between runtime program initial p q
  phis : ∀ {p q facts next i n}, opt.sroa.sroa_phis p i facts = ok (n, q, next) →
    Between runtime program initial p q
  unbox : ∀ {p q facts next i n}, opt.unbox.unbox p i facts = ok (n, q, next) →
    Between runtime program initial p q
  prepareLoop : ∀ {p q i header facts next}, SpecLoop.Preparation p q i header facts next →
    Between runtime program initial p q
  versionLoop : ∀ {p q i header worker body preheader facts next}
    (edit : SpecLoop.Version p q i header worker body preheader facts next),
    Nonempty (SpecLoop.Linked runtime (program p) (program q) (initial p) (initial q) edit)
  peephole : ∀ {p q facts next i}, opt.fold.peephole p i facts = ok (q, next) →
    Between runtime program initial p q
  gvn : ∀ {p q i n}, opt.gvn.gvn p i = ok (n, q) →
    Between runtime program initial p q
  licm : ∀ {p q facts next i n}, opt.licm.licm p i facts = ok (n, q, next) →
    Between runtime program initial p q
  sink : ∀ {p f g i n}, p.functions.val[i.val]? = some f →
    opt.sink.sink_boxes f = ok (n, g) →
    Between runtime program initial p (replaceFunction p i g)
  redirect : ∀ {p q : ssa.SsaProgram} {caller spec boxed},
    DualAbi.CallerSequence caller spec boxed p.functions q.functions →
    Nonempty (DualAbi.Linked runtime (program p) (program q) (initial p) (initial q))
  specReturn : ∀ {p q worker result}, Specret.Production p q worker result →
    ∃ related : State World → State World → Prop,
      related (initial p) (initial q) ∧
      ∀ actual : Specret.Production p q worker result, ∀ s t,
        PairedReachable (step runtime (program p)) (step runtime (program q))
          (initial p) (initial q) s t →
        related s t → Specret.Site runtime (program p) (program q) actual related s t
  forward : ∀ {p f g i n}, p.functions.val[i.val]? = some f →
    BeamcProofs.Opt.Extracted.ValidatedSteps.ForwardsTo f n g →
    Between runtime program initial p (replaceFunction p i g)

private theorem selected_after_replacement {p : ssa.SsaProgram} {f : ssa.SsaFunction} {i : Usize}
    (selected : p.functions.val[i.val]? = some f) (g : ssa.SsaFunction) :
    (replaceFunction p i g).functions.val[i.val]? = some g := by
  simp only [replaceFunction, alloc.vec.Vec.set_val_eq,
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1]

private theorem replace_same_slot (p : ssa.SsaProgram) (i : Usize) (f g : ssa.SsaFunction) :
    replaceFunction (replaceFunction p i f) i g = replaceFunction p i g := by
  unfold replaceFunction
  congr 1
  apply alloc.vec.Vec.ext
  simp [alloc.vec.Vec.set_val_eq, List.set_set]

private theorem finish_one_at_refines {World : Type} (runtime : Runtime World)
    {program : ssa.SsaProgram → Program} {initial : ssa.SsaProgram → State World}
    (links : PassRefinements runtime program initial)
    {p : ssa.SsaProgram} {i : Usize} {f g : ssa.SsaFunction}
    (selected : p.functions.val[i.val]? = some f) (ran : ∃ st st', opt.finish_one f st = ok (g, st')) :
    Between runtime program initial p (replaceFunction p i g) := by
  obtain ⟨cleaned, forwarded, _, first, middle, last⟩ := finish_one_stages ran
  have forward := links.forward (selected_after_replacement selected cleaned) middle
  rw [replace_same_slot] at forward
  have cleanup := links.cleanup (selected_after_replacement selected forwarded) last
  rw [replace_same_slot] at cleanup
  exact (links.cleanup selected first).trans (forward.trans cleanup)

/-- Assemble the stage contract through the existing proofs of the production
stages. Both flag operations are justified by their actual projection theorems. -/
theorem PassRefinements.driver {World : Type} {runtime : Runtime World}
    {program : ssa.SsaProgram → Program} {initial : ssa.SsaProgram → State World}
    (links : PassRefinements runtime program initial) :
    DriverStageRefinements runtime program initial where
  escape ran := links.projection (EscapeFlags.apply_refines ran)
  fold ran := fold_refines runtime ran program initial links.fold links.cleanup
  inlineTco ran := inline_tco_refines runtime ran program initial
    (fun run => inline_refines runtime run program initial links.inlineSite)
    links.resume links.tco links.hoist links.cleanup
  sroaDualAbi ran := sroa_dualabi_refines runtime ran program initial links.sroa links.dualAbi
  scalar := {
    pre := fun ran => scalar_pre_refines runtime ran program initial
      links.compare links.fold links.phis links.unbox links.cleanup
    speculate := fun ran => scalar_spec_refines runtime ran program initial
      links.prepareLoop links.versionLoop links.cleanup
    post := fun ran => scalar_post_refines runtime ran program initial
      links.peephole links.gvn links.licm links.sink links.cleanup
    endRound := fun ran => end_round_refines runtime ran program initial
      (fun _ stepRun => end_round_skipping_refines runtime stepRun program initial
        links.redirect links.specReturn)
  }
  finish := {
    one := finish_one_at_refines runtime links
    flags := fun ran => links.projection (finish_flags_refines ran)
  }

/-- The whole-driver theorem with the existing pass-level semantic obligations. -/
theorem optimize_program_refines_of_passes {World : Type} (runtime : Runtime World)
    {program : ssa.SsaProgram → Program} {initial : ssa.SsaProgram → State World}
    (passes : PassRefinements runtime program initial)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (core.result.Result.Ok q)) :
    Between runtime program initial p q :=
  optimize_program_refines runtime program initial passes.driver ran

end BeamcProofs.Opt.Extracted.Pipeline
