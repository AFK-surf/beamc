import BeamcProofs.Sim.BeamToSsa.LiftMixed
import BeamcProofs.Sim.BeamToSsa.LiftParallel
import BeamcProofs.Sim.BeamToSsa.LiftSourceNames
import BeamcProofs.Sim.BeamToSsa.LiftTailSource
import BeamcProofs.Sim.BeamToSsa.LiftVertical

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

/-- Project every module from the production plan, resolve its closures
in the prepared namespace, then fold checked forwarding sites. -/
def productionSource (link : BeamcProofs.Frontend.Linkage) (plan : LiftPlan)
    (literals : Nat → List (Option FullVal)) (selected : Point → Bool) :
    Option LiftGuard.SourceProgram :=
  (LiftSourceNames.projectModules link plan literals).map fun (raw, names) =>
    LiftIndirect.foldClosureTails selected (LiftSourceNames.canonicalModules names raw)

/-- The decoded closure creation at a production module index receives
the function ID selected by that module's actual prepared label table. -/
theorem production_closure_name
    {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan}
    {link : BeamcProofs.Frontend.Linkage} {literals : Nat → List (Option FullVal)}
    {raw source : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames}
    {m : beamc_core.beam.BeamModule} {mc : ssa.program.ModCtx} {moduleIndex pc arity dst : Nat}
    {row : beamc_core.beam.FunEntry} {callee : U32} {args : List FullBeam.Src}
    (prepared : lift_prepare prog = ok (.Ok plan))
    (allProjected : LiftSourceNames.projectModules link plan literals = some (raw, names))
    (moduleAt : prog.modules.val[moduleIndex]? = some m)
    (contextAt : plan.ctx.mods.val[moduleIndex]? = some mc)
    (named : BeamcProofs.Frontend.atomId link m 0 = some mc.mod_atom.val)
    (sourceProjected : LiftGuard.projectSource link m (literals moduleIndex) = some source)
    (forward : ((LiftIndirect.closureNames m mc).map Prod.fst).Nodup)
    (backward : ((LiftIndirect.closureNames m mc).map Prod.snd).Nodup)
    (member : row ∈ m.funs.val)
    (resolved : mc.label_func.val[row.label.val]? = some callee)
    (valid : callee ≠ BeamcCore.Lift.ssa.program.NONE)
    (fetch : source.fetch ⟨mc.mod_atom.val, pc⟩ = some (.reference (.exec
      (.makeFun (.local mc.mod_atom.val row.index.val arity)) args [dst]))) :
    (LiftSourceNames.canonicalModules names raw).fetch ⟨mc.mod_atom.val, pc⟩ =
      some (.reference (.exec (.makeFun (.local mc.mod_atom.val callee.val arity)) args [dst])) := by
  have sourceIsInput := LiftProgram.prepared_program (deferOnLoad := false) prepared
  obtain ⟨_, _, namesAt, fetchAt⟩ := LiftSourceNames.project_module_at allProjected
    (sourceIsInput.symm ▸ moduleAt) contextAt named sourceProjected forward backward
  apply LiftSourceNames.canonical_make_fun (fetched := (fetchAt pc).trans fetch)
  rw [namesAt]
  exact LiftIndirect.closure_name member resolved valid forward

/-- The production source retains canonical closure identities while
erasing checked forwarding frames. Every covered folded observation
exists in the canonical source before the fold. -/
theorem production_source_tail_refines
    {plan : LiftPlan} {link : BeamcProofs.Frontend.Linkage} {literals : Nat → List (Option FullVal)}
    {selected : Point → Bool} {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames}
    {runtime : Runtime World} {initial : State World}
    (projected : LiftSourceNames.projectModules link plan literals = some (raw, names))
    (covered : ∀ atState,
      BeamcProofs.Opt.Extracted.ProgramSimulation.Reachable
        (LiftGuard.sourceStep runtime (LiftIndirect.foldClosureTails selected
          (LiftSourceNames.canonicalModules names raw))) initial atState →
      LiftTailSource.Covered (LiftSourceNames.canonicalModules names raw) selected atState) :
    ∃ source, productionSource link plan literals selected = some source ∧
      BeamcProofs.Opt.FullPassSound.ObservableTraceRefines
        (fun events => ∃ fuel, (TracedStep.run (LiftGuard.sourceStep runtime source) fuel initial).1 = events)
        (fun events => ∃ fuel, (TracedStep.run
          (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw)) fuel initial).1 = events) := by
  refine ⟨_, ?_, LiftTailSource.folded_trace_refines (LiftTailSource.States.refl _ _) covered⟩
  simp [productionSource, projected]

/-- The production closure trace selects the checked module and closure
tables from the actual plan. Both lifting entry points use this source. -/
theorem production_indirect_trace
    {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan}
    {planned : alloc.vec.Vec ssa.SsaFunction} {locals : alloc.vec.Vec (alloc.vec.Vec ssa.LitNode)}
    {seq parallel : ssa.SsaProgram} {external : Exports} {target : LiftSsaExt.Program}
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {link : BeamcProofs.Frontend.Linkage} {literals : Nat → List (Option FullVal)}
    {selected : Point → Bool} {s t finish : State World} {events : Trace}
    (prepared : lift_prepare prog = ok (.Ok plan))
    (poolFits : plan.literals.val.length < 2 ^ 32)
    (sequential : lift_program prog = ok (.Ok seq))
    (finished : lift_finish plan planned locals = ok (.Ok parallel))
    (plannedLift : ∀ (i : Usize) f localLits,
      planned.val[i.val]? = some f → locals.val[i.val]? = some localLits →
        lift_planned plan i = ok (.Ok (f, localLits)))
    (sourceProjected : productionSource link plan literals selected = some source)
    (projected : LiftSsaExt.program seq external = some target)
    (agreement : StatesAgree seq target s t)
    (run : Steps (LiftGuard.sourceStep runtime source) s events finish)
    (covered : ∀ s t s' tr, StatesAgree seq target s t →
      LiftGuard.sourceStep runtime source s = .next tr s' →
      ContinuingSite runtime source target seq s t) :
    ∃ raw names, LiftSourceNames.projectModules link plan literals = some (raw, names) ∧
      source = LiftIndirect.foldClosureTails selected (LiftSourceNames.canonicalModules names raw) ∧
      seq = parallel ∧ LiftSsaExt.program parallel external = some target ∧
      ∃ rawEvents targetFinish, Steps (LiftSsaExt.step runtime target) t rawEvents targetFinish ∧
        ObservedSteps parallel runtime source target s t events rawEvents finish targetFinish ∧
        StatesAgree parallel target finish targetFinish := by
  obtain ⟨⟨raw, names⟩, decoded, formed⟩ := Option.map_eq_some_iff.mp sourceProjected
  exact ⟨raw, names, decoded, formed.symm,
    production_continuing_trace prepared poolFits sequential finished plannedLift projected agreement run covered⟩

/-- A pure parallel run also supplies the sequential entry result when all
rows lift at the prepared literal base. If the linked program fits the
standard SSA machine, the target trace is available at that interface. -/
theorem production_parallel_trace
    {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan}
    {planned : LiftParallel.Functions} {locals : alloc.vec.Vec LiftParallel.Literals}
    {parallel : ssa.SsaProgram} {external : Exports} {target : LiftSsaExt.Program}
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s t finish : State World} {events : Trace}
    (prepared : lift_prepare prog = ok (.Ok plan))
    (finished : lift_finish plan planned locals = ok (.Ok parallel))
    (sameBase : ∀ i < planned.val.length,
      BeamcProofs.Opt.Extracted.LiftAssembly.poolPrefix plan.literals locals.deref i = plan.literals.val)
    (plannedLift : ∀ (i : Usize) f localLits,
      planned.val[i.val]? = some f → locals.val[i.val]? = some localLits →
        lift_planned plan i = ok (.Ok (f, localLits)))
    (projected : LiftSsaExt.program parallel external = some target)
    (agreement : StatesAgree parallel target s t)
    (run : Steps (LiftGuard.sourceStep runtime source) s events finish)
    (covered : ∀ s t s' tr, StatesAgree parallel target s t →
      LiftGuard.sourceStep runtime source s = .next tr s' →
      ContinuingSite runtime source target parallel s t) :
    lift_program prog = ok (.Ok parallel) ∧
      ∃ rawEvents targetFinish,
        Steps (LiftSsaExt.step runtime target) t rawEvents targetFinish ∧
        (LiftVertical.Representable target →
          Steps (FullSsa.step runtime (LiftVertical.project target)) t rawEvents targetFinish) ∧
        ObservedSteps parallel runtime source target s t events rawEvents finish targetFinish ∧
        StatesAgree parallel target finish targetFinish := by
  refine ⟨LiftParallel.sequential_at_prepared_base prepared finished sameBase plannedLift, ?_⟩
  obtain ⟨rawEvents, targetFinish, steps, observed, related⟩ :=
    LiftMixed.continuing_local_trace projected agreement run covered
  exact ⟨rawEvents, targetFinish, steps, fun full => LiftVertical.continuing_steps full steps,
    observed, related⟩

end BeamcProofs.Sim.BeamToSsa.LiftTrace
