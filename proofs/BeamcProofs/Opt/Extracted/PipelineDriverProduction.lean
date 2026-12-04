import BeamcProofs.Opt.Extracted.PipelineDriver
import BeamcProofs.Opt.Extracted.PipelineDriverFold
import BeamcProofs.Opt.Extracted.PipelineDriverInline
import BeamcProofs.Opt.Extracted.PipelineDriverScalarSites
import BeamcProofs.Opt.Extracted.PipelineSroa

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open FullPassSound.Fold (FoldExecution)

/-- Concrete inputs to the stages linked here. They mention the actual
production edits and the state or fact evidence consumed by their proofs. -/
structure ProductionDriverInputs {World : Type} (ctx : DriverProjection World)
    (runtime : Runtime World) : Prop where
  cleanup : ∀ {p i f g}, p.functions.val[i.val]? = some f → opt.rewrite.cleanup f = ok g →
    CleanupSites ctx runtime p i
  fold : ∀ {p q i facts next useExec} (run : FoldExecution p q i facts next useExec),
    Nonempty (FoldSite ctx runtime run)
  inline : ∀ {p q facts next key}, InlineSite.Production p q facts next key →
    Nonempty (ReachableSites runtime (ctx.program p) (ctx.program q) (ctx.initial p) (ctx.initial q)
      (fun related s t => ∀ edit : InlineSite.Production p q facts next key,
        InlineRefinement.Site runtime (ctx.program p) (ctx.program q) edit related s t))
  tco : ∀ {p q i facts next count}, opt.tco.tco p i facts = ok (count, q, next) →
    q ≠ p → Nonempty (TcoSites ctx runtime p q i)
  hoist : ∀ {p f g i facts next count}, p.functions.val[i.val]? = some f →
    opt.bsm.hoist_starts f facts i = ok (count, g, next) →
    ∀ {source target old new header} (edit : Bsm.Hoist source target old new i header),
      Nonempty (Bsm.Linked runtime
        (ctx.program (replaceFunction p i source)) (ctx.program (replaceFunction p i target))
        (ctx.initial (replaceFunction p i source)) (ctx.initial (replaceFunction p i target)) edit)
  finish : ∀ {p i f g}, p.functions.val[i.val]? = some f → opt.finish_one f = ok g →
    FinishSites ctx runtime p i
  sroa : ∀ {p q i arity} (edit : Sroa.AppliedOne p q i arity),
    Nonempty (Sroa.ApplicationLink runtime (ctx.program p) (ctx.program q) (ctx.initial p) (ctx.initial q) edit)
  dualAbi : ∀ {p q known witness wid}, opt.dualabi.valid p known witness = ok true →
    DualAbi.Specialized p q (UScalar.cast .Usize witness.func) wid
      witness.param_types.deref witness.ret_types.deref →
    Nonempty (DualAbi.Linked runtime (ctx.program p) (ctx.program q) (ctx.initial p) (ctx.initial q))
  scalar : ScalarDriverSites ctx runtime

theorem ProductionDriverInputs.driver {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} (inputs : ProductionDriverInputs ctx runtime) :
    DriverStageRefinements runtime ctx.program ctx.initial := by
  have cleanup : CleanupLink runtime ctx.program ctx.initial := fun selected ran =>
    cleanup_function_refines selected ran (inputs.cleanup selected ran)
  have inline : ∀ {run out}, opt.opt_inline run = ok out →
      Between runtime ctx.program ctx.initial run.p out.p := by
    intro run out ran
    apply inline_refines runtime ran ctx.program ctx.initial
    intro p q facts next key edit
    obtain ⟨sites⟩ := inputs.inline edit
    exact ⟨sites.related, sites.entry, fun actual s t reached related => sites.atSite s t reached related actual⟩
  exact {
    escape := ctx.escape runtime
    fold := fun ran => fold_refines runtime ran ctx.program ctx.initial
      (fun ran => fold_function_refines ran inputs.fold) cleanup
    inlineTco := fun ran => inline_tco_refines runtime ran ctx.program ctx.initial inline
      (fun ran => tco_function_refines ran (inputs.tco ran))
      (fun selected ran => hoist_function_refines selected ran (inputs.hoist selected ran)) cleanup
    sroaDualAbi := fun ran => sroa_dualabi_refines runtime ran ctx.program ctx.initial inputs.sroa inputs.dualAbi
    scalar := inputs.scalar.stages inputs.fold cleanup
    finish := {
      one := fun selected ran => finish_function_refines selected ran cleanup (inputs.finish selected ran)
      flags := ctx.finish_flags runtime
    }
  }

/-- Successful production optimization preserves traces and terminal results
between its linked FullSsa endpoints. Each stage uses the extracted
production proof with its local certificates. -/
theorem optimize_program_refines_linked {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} (inputs : ProductionDriverInputs ctx runtime)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {source target : Program}
    (ran : opt.optimize_program p plan = ok (.Ok q))
    (before : CoreToFullSsa.program p (ctx.external p) = some source)
    (after : CoreToFullSsa.program q (ctx.external q) = some target) :
    ForwardRewrite.Refines runtime source target (ctx.entry source) (ctx.entry target) := by
  have sound := optimize_program_refines runtime ctx.program ctx.initial inputs.driver ran
  simpa only [Between, DriverProjection.initial, ctx.program_eq before, ctx.program_eq after] using sound

theorem optimize_program_with_stats_refines_linked {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} (inputs : ProductionDriverInputs ctx runtime)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats} {source target : Program}
    (ran : opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)))
    (before : CoreToFullSsa.program p (ctx.external p) = some source)
    (after : CoreToFullSsa.program q (ctx.external q) = some target) :
    ForwardRewrite.Refines runtime source target (ctx.entry source) (ctx.entry target) := by
  have sound := optimize_program_with_stats_refines runtime ctx.program ctx.initial inputs.driver ran
  simpa only [Between, DriverProjection.initial, ctx.program_eq before, ctx.program_eq after] using sound

end BeamcProofs.Opt.Extracted.Pipeline
