import BeamcProofs.Sim.BeamToSsa.LiftMixed
import BeamcProofs.Sim.BeamToSsa.LiftProgram

namespace BeamcProofs.Sim.BeamToSsa.LiftTrace

open Aeneas Aeneas.Std Result BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program (LiftPlan lift_prepare lift_planned lift_finish lift_program)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps)
open LiftMixed (StatesAgree ContinuingSite ObservedSteps)

/-- A locally covered source trace is simulated by the same linked program
at both production lifting entry points. The parallel result is obtained
from the actual prepared plan, planned function rows, and final assembly. -/
theorem production_continuing_trace
    {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan}
    {planned : alloc.vec.Vec ssa.SsaFunction} {locals : alloc.vec.Vec (alloc.vec.Vec ssa.LitNode)}
    {seq parallel : ssa.SsaProgram} {external : Exports} {target : LiftSsaExt.Program}
    {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s t finish : State World} {events : Trace}
    (prepared : lift_prepare prog = ok (.Ok plan))
    (poolFits : plan.literals.val.length < 2 ^ 32)
    (sequential : lift_program prog = ok (.Ok seq))
    (finished : lift_finish plan planned locals = ok (.Ok parallel))
    (plannedLift : ∀ (i : Usize) f localLits,
      planned.val[i.val]? = some f → locals.val[i.val]? = some localLits →
        lift_planned plan i = ok (.Ok (f, localLits)))
    (projected : LiftSsaExt.program seq external = some target)
    (agreement : StatesAgree seq target s t)
    (run : Steps (LiftGuard.sourceStep runtime source) s events finish)
    (coverage : ∀ s t s' tr, StatesAgree seq target s t →
      LiftGuard.sourceStep runtime source s = .next tr s' →
      ContinuingSite runtime source target seq s t) :
    seq = parallel ∧ LiftSsaExt.program parallel external = some target ∧
      ∃ raw targetFinish, Steps (LiftSsaExt.step runtime target) t raw targetFinish ∧
        ObservedSteps parallel runtime source target s t events raw finish targetFinish ∧
        StatesAgree parallel target finish targetFinish := by
  have same := LiftProgram.sequential_parallel_of_related prepared poolFits sequential finished plannedLift
  subst parallel
  exact ⟨rfl, projected, LiftMixed.continuing_local_trace projected agreement run coverage⟩

/-- An uncaught source exception is preserved through both production
entry points, including any silent target setup before the final raise. -/
theorem production_raise_exit
    {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan}
    {planned : alloc.vec.Vec ssa.SsaFunction} {locals : alloc.vec.Vec (alloc.vec.Vec ssa.LitNode)}
    {seq parallel : ssa.SsaProgram} {external : Exports} {target : LiftSsaExt.Program}
    {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s t finish : State World}
    {events exitEvents : Trace} {final : Final} {exception : Exception}
    (prepared : lift_prepare prog = ok (.Ok plan))
    (poolFits : plan.literals.val.length < 2 ^ 32)
    (sequential : lift_program prog = ok (.Ok seq))
    (finished : lift_finish plan planned locals = ok (.Ok parallel))
    (plannedLift : ∀ (i : Usize) f localLits,
      planned.val[i.val]? = some f → locals.val[i.val]? = some localLits →
        lift_planned plan i = ok (.Ok (f, localLits)))
    (projected : LiftSsaExt.program seq external = some target)
    (agreement : StatesAgree seq target s t)
    (run : Steps (LiftGuard.sourceStep runtime source) s events finish)
    (coverage : ∀ s t s' tr, StatesAgree seq target s t →
      LiftGuard.sourceStep runtime source s = .next tr s' →
      ContinuingSite runtime source target seq s t)
    (beamRaise : LiftBranchTrace.RaiseSource runtime source finish exception)
    (targetRaise : ∀ arrived, StatesAgree seq target finish arrived →
      LiftBranchTrace.RaiseTarget runtime target finish arrived exception)
    (exits : LiftGuard.sourceStep runtime source finish = .done exitEvents final) :
    seq = parallel ∧ LiftSsaExt.program parallel external = some target ∧
      ∃ raw setup arrived ready,
        ObservedSteps parallel runtime source target s t events raw finish arrived ∧
        Steps (LiftSsaExt.step runtime target) arrived setup ready ∧
        LiftSsaExt.step runtime target ready = .done exitEvents final ∧
        BeamcProofs.Opt.FullPassSound.eraseRuntimeEvents (setup ++ exitEvents) =
          BeamcProofs.Opt.FullPassSound.eraseRuntimeEvents exitEvents := by
  obtain ⟨rfl, compiled, raw, arrived, _, observed, related⟩ :=
    production_continuing_trace prepared poolFits sequential finished plannedLift projected agreement run coverage
  obtain ⟨setup, ready, steps, targetExit, visible⟩ :=
    LiftMixed.matched_raise_site_exit beamRaise (targetRaise arrived related) related exits
  exact ⟨rfl, compiled, raw, setup, arrived, ready, observed, steps, targetExit, visible⟩

/-- The production closure trace uses the prepared module table to name
the source closures and normalizes only selected forwarding call sites. -/
theorem production_indirect_trace
    {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan}
    {planned : alloc.vec.Vec ssa.SsaFunction} {locals : alloc.vec.Vec (alloc.vec.Vec ssa.LitNode)}
    {seq parallel : ssa.SsaProgram} {external : Exports} {target : LiftSsaExt.Program}
    {runtime : Runtime World} {rawSource : LiftGuard.SourceProgram}
    {link : BeamcProofs.Frontend.Linkage} {literals : List (Option FullVal)}
    {m : beamc_core.beam.BeamModule} {mc : ssa.program.ModCtx} {moduleIndex : Nat}
    {selected : Point → Bool} {s t finish : State World} {events : Trace}
    (prepared : lift_prepare prog = ok (.Ok plan))
    (poolFits : plan.literals.val.length < 2 ^ 32)
    (sequential : lift_program prog = ok (.Ok seq))
    (finished : lift_finish plan planned locals = ok (.Ok parallel))
    (plannedLift : ∀ (i : Usize) f localLits,
      planned.val[i.val]? = some f → locals.val[i.val]? = some localLits →
        lift_planned plan i = ok (.Ok (f, localLits)))
    (_moduleAt : prog.modules.val[moduleIndex]? = some m)
    (_contextAt : plan.ctx.mods.val[moduleIndex]? = some mc)
    (_sourceProjected : LiftGuard.projectSource link m literals = some rawSource)
    (projected : LiftSsaExt.program seq external = some target)
    (agreement : StatesAgree seq target s t) :
    let source := LiftIndirect.foldClosureTails selected
      (LiftIndirect.canonicalSource (LiftIndirect.closureNames m mc) mc.mod_atom.val rawSource)
    Steps (LiftGuard.sourceStep runtime source) s events finish →
    (∀ s t s' tr, StatesAgree seq target s t →
      LiftGuard.sourceStep runtime source s = .next tr s' →
      ContinuingSite runtime source target seq s t) →
    seq = parallel ∧ LiftSsaExt.program parallel external = some target ∧
      ∃ raw targetFinish, Steps (LiftSsaExt.step runtime target) t raw targetFinish ∧
        ObservedSteps parallel runtime source target s t events raw finish targetFinish ∧
        StatesAgree parallel target finish targetFinish := by
  intro source run covered
  exact production_continuing_trace prepared poolFits sequential finished plannedLift projected agreement run covered

end BeamcProofs.Sim.BeamToSsa.LiftTrace
