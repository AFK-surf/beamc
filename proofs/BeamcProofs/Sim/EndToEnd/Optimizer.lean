import BeamcProofs.Opt.Extracted.PipelineDriverChecks
import BeamcProofs.Opt.Extracted.PipelineDriverProduction
import BeamcProofs.Sim.EndToEnd.OptimizerNative

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std Result
open BeamcProofs.Spec
open FullMachine (State)
open Opt.Extracted
open Opt.Extracted.Pipeline (DriverProjection ProductionDriverInputs
  optimize_program_refines_linked optimize_program_with_stats_refines_linked
  optimize_program_checks optimize_program_with_stats_checks)

theorem OptimizerResult.checks {p q plan} (ran : OptimizerResult p plan q) :
    BeamcCore.Opt.opt.wf.check_program p = ok (.Ok ()) ∧
      ∃ facts, BeamcCore.Opt.opt.facts.check p plan.value_facts.deref = ok facts := by
  cases ran with
  | plain ran => exact optimize_program_checks ran
  | withStats ran => exact optimize_program_with_stats_checks ran

private theorem OptimizerResult.refines {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} (inputs : ProductionDriverInputs ctx runtime)
    {p q plan} (ran : OptimizerResult p plan q)
    {source target : FullSsa.Program}
    (before : CoreToFullSsa.program p (ctx.external p) = some source)
    (after : CoreToFullSsa.program q (ctx.external q) = some target) :
    ForwardRewrite.Refines runtime source target (ctx.entry source) (ctx.entry target) := by
  cases ran with
  | plain ran => exact optimize_program_refines_linked inputs ran before after
  | withStats ran => exact optimize_program_with_stats_refines_linked inputs ran before after

/-- The uniform production-site proof remains available as a constructor for
the certificate. Its frontend bridge may be reflexive for identical projections. -/
theorem VerifiedOptimizerRun.of_driver {World : Type} {runtime : Runtime World}
    {ctx : DriverProjection World} (inputs : ProductionDriverInputs ctx runtime)
    {p plan q source input target} {start : State World} (ran : OptimizerResult p plan q)
    (before : CoreToFullSsa.program p (ctx.external p) = some input)
    (after : CoreToFullSsa.program q (ctx.external q) = some target)
    (frontend : ForwardRewrite.Refines runtime source input start (ctx.entry input)) :
    VerifiedOptimizerRun runtime p plan q source target start (ctx.entry target) :=
  ⟨ran, ctx.external p, ctx.external q, input, ctx.entry input, before, after, frontend,
    ran.refines inputs before after⟩

end BeamcProofs.Sim.EndToEnd
