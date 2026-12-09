import BeamcProofs.Sim.BeamToSsa.LiftLinkedRowCoverage
import BeamcProofs.Sim.EndToEnd.LiftOptimizerEscape

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine
open BeamToSsa
open BeamcProofs.Opt.Extracted
open Pipeline (Between DriverProjection DriverStageRefinements)

/-- An optimizer endpoint is obtained from the production-linked code and
local function rows. Callers can use the same driver projection for both
the reference and extended links. -/
theorem linkedOptimizerProgram_eq_from_rows {World : Type} (ctx : DriverProjection World)
    {p : ssa.SsaProgram} {code : LiftSsaExt.Program}
    (linked : LiftSsaExt.program p (ctx.external p) = some code)
    (rows : LiftVertical.LinkedFunctionRows p) :
    linkedOptimizerProgram ctx.external ctx.fallback p = LiftVertical.project code :=
  linkedOptimizerProgram_eq linked (LiftVertical.representable_of_linked_function_rows linked rows)

/-- Either optimizer entry point can use local lowering facts at both ends
of the production driver. Its stage certificates continue to describe the
same projection used to build each endpoint. -/
theorem OptimizerResult.refines_linked_rows {World : Type} (ctx : DriverProjection World)
    {runtime : Runtime World} {p plan q} (ran : OptimizerResult p plan q)
    (stages : DriverStageRefinements runtime (linkedOptimizerProgram ctx.external ctx.fallback)
      (fun code => ctx.entry (linkedOptimizerProgram ctx.external ctx.fallback code)))
    {before after : LiftSsaExt.Program}
    (linkedBefore : LiftSsaExt.program p (ctx.external p) = some before)
    (linkedAfter : LiftSsaExt.program q (ctx.external q) = some after)
    (beforeRows : LiftVertical.LinkedFunctionRows p) (afterRows : LiftVertical.LinkedFunctionRows q) :
    ForwardRewrite.Refines runtime (LiftVertical.project before) (LiftVertical.project after)
      (ctx.entry (LiftVertical.project before)) (ctx.entry (LiftVertical.project after)) :=
  ran.refines_linked_lift stages linkedBefore linkedAfter
    (LiftVertical.representable_of_linked_function_rows linkedBefore beforeRows)
    (LiftVertical.representable_of_linked_function_rows linkedAfter afterRows)

/-- The accepted production optimizer entry discharges its escape
refinement directly on the linked projection. -/
theorem linkedOptimizer_begin {World : Type} (ctx : DriverProjection World)
    (runtime : Runtime World) {p : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {run : opt.OptRun} (ran : opt.opt_begin p plan = ok (core.result.Result.Ok run)) :
    Between runtime (linkedOptimizerProgram ctx.external ctx.fallback)
      (fun code => ctx.entry (linkedOptimizerProgram ctx.external ctx.fallback code)) p run.p :=
  Pipeline.begin_refines runtime _ _ (linkedOptimizer_escape ctx runtime) ran

end BeamcProofs.Sim.EndToEnd
