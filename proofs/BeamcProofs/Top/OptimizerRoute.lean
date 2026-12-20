/-
The optimizer hop of the top-level theorem (`OpenObligations.optRefines`), along the only route
`main` had to it before `OptimizerParts`: `VerifiedOptimizerRun.of_optimize_program_plain_static`, i.e.
`OptimizerPrefix.StaticInput` for every execution of the extracted optimizer.

`OptimizerStaticRoute.refines` proves that the route gives the same refinement as
`OpenObligations.optRefines`. The route's fields are of
three kinds (Front K / K2 audits of 2026-12-10):
* (a) `verify_code` input premises of a pass — 14 rows in K2's table;
* (b) "changed nothing" restrictions: the field is only satisfiable when the pass left the
  program unchanged (inline in `.unchanged` mode, schedule, dual_abi, spec_loops,
  redirect_all / spec_return, remat, unroll; forward in default mode);
* (c) proved but not wired in: `ForwardAlias.forward_sound` (recorded mode only).

Because of (b), the route cannot be taken for a production run in which one of those passes
changes reachable code. See the interface-mismatch list in the PR.
-/
import BeamcProofs.Top.Obligations
import BeamcProofs.Top.LiftedNoApply
import BeamcProofs.Sim.EndToEnd.OptimizerStatic

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.EndToEnd
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.Extracted

/-- One `optimize_program` invocation with statistics, as `StaticInput` quantifies it. -/
abbrev OptExecution (p q : ssa.SsaProgram) (plan : witness.ProgramWitness) :=
  ∀ {stats : opt.OptStats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    OptimizerPrefix.Execution p plan q stats → Prop

/-- The fields of `OptimizerPrefix.StaticInput` (default `.unchanged` inline mode and default
finish check) for every execution, plus the program-level premises of
`of_optimize_program_plain_static`. -/
structure OptimizerStaticRoute {World : Type} (runtime : Runtime World) (p q : ssa.SsaProgram)
    (plan : witness.ProgramWitness) (external : Exports) (input target : FullSsa.Program) : Type 1 where
  /-- [W] The pass contract the production stage is proved under. -/
  contract : ProgramPassContract
  /-- [O] `OPT-CONTRACT` (Front K): the runtime satisfies it. -/
  valid : contract runtime
  /-- [O] `OPT-IN-LINK` (Front K): the lifted program is in the `CoreToFullSsa` domain. -/
  before : CoreToFullSsa.program (funIndex := none) p external = some input
  /-- [O] `OPT-OUT-LINK` (Front K): so is the optimizer output. -/
  after : CoreToFullSsa.program (funIndex := none) q external = some target
  /-- [O] `OPT-EXTERNAL` (Front K): imports have no code in the program. -/
  outside : ScalarPost.ExternalWithoutCode external
  /-- [O] `OPT-RTLINK` (Front K): the lifted program's atoms agree with the runtime's. -/
  linked : input.RuntimeLinked runtime
  /-- [O] `OPT-ROWS-LINK` (Front K): the intermediate programs after fold, inline and prepare are in
  the `CoreToFullSsa` domain. -/
  stagesLink : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      (∃ code, CoreToFullSsa.program (funIndex := none) execution.foldChecked.p external = some code) ∧
      (∃ code, CoreToFullSsa.program (funIndex := none) execution.inlineChecked.p external = some code) ∧
      (∃ code, CoreToFullSsa.program (funIndex := none) execution.prepared.p external = some code)
  /-- [O] `OPT-FOLD` kind (a): K2 rows 1–4 (`opt_fold` on the lift output, prune / merge / dce
  of the fold cleanup). -/
  fold : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      OptFold.StaticInput contract execution.begun external
  /-- [O] `OPT-IN-LINK` (Front K): the optimizer's input is the lifter's output. With `pinned` it
  gives the stages' callee fact (`LiftedNoApply.exportsNotApplyUnder`: no export of `p` is named
  `erlang:apply/2,3`; each stage reads it on its own input through `Fold.ExportsWithin`). -/
  lifted : ∃ beam, BeamcCore.Lift.ssa.program.lift_program beam = ok (.Ok p)
  /-- [O] `OPT-CONTRACT` (Front K): the contract pins the runtime's atom names to the lifted
  program's atom table (`Fold.BuiltinReturns`). -/
  pinned : ∀ {World : Type} (runtime : Runtime World), contract runtime →
    runtime.atomNames = p.atom_table.val
  /-- [O] `OPT-INLINE-KEYS` kind (b): inline changed nothing (`.unchanged` mode). The changed-output
  theorems `InlineRefinement.semantic_refinement` / `InlineResolve.semantic_refinement` keep the
  open premise `cover`. -/
  inlineKeys : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      InlineTco.CheckMode.unchanged.inlineInput execution.foldChecked external
  /-- [O] `OPT-TCO` kinds (a) + (b): K2 rows 5–6 (tco on the inline output, bsm hoist on the tco
  output), in `.unchanged` inline mode. -/
  inlineTco : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      InlineTco.CheckMode.unchanged.tcoInput execution.foldChecked external
  /-- [O] `OPT-SROA` kinds (a) + (b): K2 row 7 (sroa input) and `noSpecializations` (dual_abi,
  redirect_all, spec_return changed nothing). -/
  specialize : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      Sroa.DriverChecks execution.inlineChecked execution.specialized plan external
  /-- [O] `OPT-ROUNDS` kinds (a) + (b): K2 rows 8–13 (scalar fold, unbox, peephole, gvn, licm) and
  `speculate` (spec_loops changed nothing). -/
  rounds : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      ScalarRounds.StaticInput contract execution.prepared external
  /-- [O] `OPT-FINISH` kinds (a) + (b): K2 row 14 (sink on the cleanup output), forwarding count 0,
  `remat_consts` and `unroll` changed nothing. Kind (c): `ForwardAlias.forward_sound` is proved
  but only the recorded finish check uses it. -/
  finish : ∀ {stats}, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
    ∀ execution : OptimizerPrefix.Execution p plan q stats,
      ∀ {last}, ScalarRounds.ReachedFinish execution.prepared last → Finish.StaticInput last external

/-- The static route gives the optimizer hop of the top-level theorem, from the
lifted entry to the optimized entry of every valid exported call. -/
theorem OptimizerStaticRoute.refines {World : Type} {runtime : Runtime World}
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {external : Exports}
    {input target : FullSsa.Program} {lifted : LiftSsaExt.Program}
    (route : OptimizerStaticRoute runtime p q plan external input target)
    (ran : opt.optimize_program p plan = ok (.Ok q))
    (linkedLift : LiftSsaExt.program (funIndex := none) p external = some lifted)
    {call : ExportedCall} {process : Process World} {sourcePoint targetPoint : Point}
    (callValid : call.ValidFor input) (sourceEntry : call.entry input = some sourcePoint)
    (targetEntry : call.entry target = some targetPoint) :
    ForwardRewrite.Refines runtime (LiftVertical.project lifted) target
      (State.initial sourcePoint process call.args) (State.initial targetPoint process call.args) := by
  have checked : ∀ {stats : opt.OptStats},
      opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) →
      ∀ execution : OptimizerPrefix.Execution p plan q stats,
        Nonempty (OptimizerPrefix.StaticInput route.contract execution external) := by
    obtain ⟨_, lifts⟩ := route.lifted
    have callees : Fold.ExportsNotApplyUnder route.contract p :=
      LiftedNoApply.exportsNotApplyUnder lifts (fun runtime valid => route.pinned runtime valid)
    intro stats withStats execution
    obtain ⟨⟨folded, foldLowered⟩, ⟨inlined, inlineLowered⟩, ⟨prepared, prepareLowered⟩⟩ :=
      route.stagesLink withStats execution
    exact ⟨OptimizerPrefix.StaticInput.mk folded inlined prepared foldLowered inlineLowered
      prepareLowered (route.inlineKeys withStats execution) (route.fold withStats execution)
      callees (route.inlineTco withStats execution) (route.specialize withStats execution)
      (route.rounds withStats execution) (route.finish withStats execution)⟩
  have run := VerifiedOptimizerRun.of_optimize_program_plain_static route.valid ran route.before
    route.after route.outside checked
    (Pipeline.refines_refl runtime input (State.initial sourcePoint process call.args))
    route.linked callValid sourceEntry targetEntry
  exact ((CheckedCompilerOptimization.of_verified_projection linkedLift route.before run).refines
    linkedLift).2.2

end BeamcProofs.Top
