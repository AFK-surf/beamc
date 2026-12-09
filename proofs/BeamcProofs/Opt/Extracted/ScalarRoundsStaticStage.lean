import BeamcProofs.Opt.Extracted.ScalarRoundsExecution
import BeamcProofs.Opt.Extracted.ScalarPreStaticStage
import BeamcProofs.Opt.Extracted.ScalarPostStaticStage
import BeamcProofs.Opt.Extracted.SroaDualAbiStaticStage

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.ScalarRounds

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa FullPassSound

/-- The pre and post pipelines executed by one slot. Their equations retain
unboxing and both cleanup calls at each boundary. -/
structure RowStages {round : U32} {before after : opt.OptRun} {fi : Usize}
    (row : Row round before after fi) where
  pre : ScalarPre.Execution before.p row.preProgram fi before.fx row.preFacts
  post : ScalarPost.Execution row.specialized.p after.p fi row.specialized.fx after.fx

inductive SweepHistory {initial : opt.OptRun} {round : U32} :
    {last : opt.OptRun} → {fi : Usize} → Sweep initial round last fi → Prop where
  | start : SweepHistory Sweep.start
  | step {before after fi next} {prior : Sweep initial round before fi}
      {inside : fi.val < before.p.functions.val.length} {row : Row round before after fi}
      {advance : fi + 1#usize = ok next}
      (previous : SweepHistory prior) (stages : RowStages row) :
      SweepHistory (Sweep.step prior inside row advance)

theorem Sweep.with_stages {initial last : opt.OptRun} {round : U32} {fi : Usize}
    (sweep : Sweep initial round last fi) : SweepHistory sweep := by
  induction sweep with
  | start => exact .start
  | step _ inside row advance ih =>
    obtain ⟨pre⟩ := ScalarPre.execution row.pre
    obtain ⟨post⟩ := ScalarPost.execution row.post
    exact .step (inside := inside) (advance := advance) ih ⟨pre, post⟩

/-- Retain the actual function sweep and the end-round transition for every
round run by the top-level loop. -/
inductive StageHistory {initial : opt.OptRun} :
    {out : opt.OptRun} → {round : U32} → History initial out round → Prop where
  | start : StageHistory History.start
  | step {before after : opt.OptRun} {round next : U32} {prior : History initial before round}
      {inside : round < opt.SCALAR_ROUNDS} {actual : opt.scalar_round before round = ok after}
      {advance : round + 1#u32 = ok next} {last : opt.OptRun} {fi : Usize}
      {sweep : Sweep before round last fi} (previous : StageHistory prior)
      (stages : SweepHistory sweep) (ended : opt.opt_end_round last round = ok after) :
      StageHistory (History.step prior inside actual advance)

theorem History.with_stages {initial out : opt.OptRun} {round : U32}
    (history : History initial out round) : StageHistory history := by
  induction history with
  | start => exact .start
  | step _ inside actual advance ih =>
    obtain ⟨_, _, sweep, finish⟩ := round_execution actual
    exact .step (inside := inside) (actual := actual) (advance := advance) ih sweep.with_stages finish

/-- Keep the enabled loop's history, or the disabled branch with its exact
prepared finish input. -/
def FinishHistory (prepared last : opt.OptRun) : Prop :=
  (opt.rounds_enabled prepared = ok false ∧ last = prepared) ∨
    (opt.rounds_enabled prepared = ok true ∧
      opt.optimize_program_with_stats_loop prepared 0#u32 = ok last ∧
      ∃ (round : U32) (history : History prepared last round), StageHistory history)

theorem finish_history_of_reached {prepared last : opt.OptRun}
    (reached : ReachedFinish prepared last) : FinishHistory prepared last := by
  rcases reached with disabled | ⟨enabled, ran⟩
  · exact .inl disabled
  · obtain ⟨round, history⟩ := history_of_run ran
    exact .inr ⟨enabled, ran, round, history, history.with_stages⟩

/-- The production loop speculation scan returns no workers and keeps the
original code. A rejected attempt that keeps a preheader edit fails this
check even when no worker was created. -/
def NoLoopEdits (run : opt.OptRun) (fi : Usize) : Prop :=
  ∃ facts, opt.spec.spec_loops run.p fi run.fx run.no_spec =
    ok (alloc.vec.Vec.new Usize, run.p, facts)

theorem scalar_spec_unchanged {run out : opt.OptRun} {fi : Usize}
    (checked : NoLoopEdits run fi) (ran : opt.scalar_spec run fi = ok out) :
    out.p = run.p ∧ out.specs = run.specs := by
  obtain ⟨facts, checked⟩ := checked
  unfold opt.scalar_spec at ran
  rw [checked, bind_ok] at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  have empty : alloc.vec.Vec.is_empty (alloc.vec.Vec.new Usize) = ok true := rfl
  simp only [empty, bind_ok] at ran
  cases ok_injective ran
  exact ⟨rfl, rfl⟩

def Row.preRun {round : U32} {before after : opt.OptRun} {fi : Usize}
    (row : Row round before after fi) : opt.OptRun :=
  { before with p := row.preProgram, fx := row.preFacts, st := row.preStats }

theorem Row.speculation_preserves {round : U32} {before after : opt.OptRun} {fi : Usize}
    (row : Row round before after fi) (checked : round = 1#u32 → NoLoopEdits row.preRun fi) :
    row.specialized.p = row.preProgram ∧ row.specialized.specs = before.specs := by
  have ran := row.speculate
  change (if round = 1#u32 then opt.scalar_spec row.preRun fi else ok row.preRun) = _ at ran
  by_cases enabled : round = 1#u32
  · rw [ite_eq_left enabled] at ran
    exact scalar_spec_unchanged (checked enabled) ran
  · rw [ite_eq_right enabled] at ran
    have same := (ok_injective ran).symm
    have specsSame : row.specialized.specs = row.preRun.specs := congrArg opt.OptRun.specs same
    exact ⟨congrArg opt.OptRun.p same, specsSame⟩

structure RowChecks {round : U32} {before after : opt.OptRun} {fi : Usize}
    (row : Row round before after fi) (external : Exports) where
  preCode : Program
  resultCode : Program
  preLowered : CoreToFullSsa.program row.preProgram external = some preCode
  resultLowered : CoreToFullSsa.program after.p external = some resultCode
  pre : before.p ≠ row.preProgram → ∀ phases : ScalarPre.Execution before.p row.preProgram fi before.fx row.preFacts,
    Nonempty (ScalarPre.StaticInput phases external)
  speculate : round = 1#u32 → NoLoopEdits row.preRun fi
  post : row.specialized.p ≠ after.p → ∃ f, row.specialized.p.functions.val[fi.val]? = some f ∧
    ∀ phases : ScalarPost.Execution row.specialized.p after.p fi row.specialized.fx after.fx,
      Nonempty (ScalarPost.StaticInput phases f external)

/-- Check every row visited by the actual optimizer, with its current
program and facts. The checks do not mention runtime states or simulation. -/
def StaticInput (initial : opt.OptRun) (external : Exports) : Prop :=
  ∀ {round : U32} {start before after : opt.OptRun} {fi : Usize},
    History initial start round → Sweep start round before fi →
    fi.val < before.p.functions.val.length →
    ∀ row : Row round before after fi, Nonempty (RowChecks row external)

private theorem post_execution_eq {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (first second : ScalarPost.Execution p q fi facts next) : first = second := by
  rcases first with ⟨peeled, numbered, hoisted, peeledFacts, beforeFirst, firstClean,
    beforeSecond, secondClean, sunk, removed, moved, boxes, peel, gvn, readFirst, cleanFirst, licm,
    readSecond, cleanSecond, sinkSelected, sink, saved⟩
  rcases second with ⟨peeled', numbered', hoisted', peeledFacts', beforeFirst', firstClean',
    beforeSecond', secondClean', sunk', removed', moved', boxes', peel', gvn', readFirst', cleanFirst', licm',
    readSecond', cleanSecond', sinkSelected', sink', saved'⟩
  cases ok_injective (peel.symm.trans peel')
  cases ok_injective (gvn.symm.trans gvn')
  cases Option.some.inj (readFirst.symm.trans readFirst')
  cases ok_injective (cleanFirst.symm.trans cleanFirst')
  cases ok_injective (licm.symm.trans licm')
  cases Option.some.inj (readSecond.symm.trans readSecond')
  cases ok_injective (cleanSecond.symm.trans cleanSecond')
  cases ok_injective (sink.symm.trans sink')
  rfl

private theorem row_stage {contract : ProgramPassContract}
    {round : U32} {before after : opt.OptRun} {fi : Usize} {external : Exports} {source : Program}
    (row : Row round before after fi) (stages : RowStages row) (checked : RowChecks row external)
    (lowered : CoreToFullSsa.program before.p external = some source)
    (outside : ScalarPost.ExternalWithoutCode external) :
    ProductionOptStage contract source checked.resultCode ∧ after.specs = before.specs := by
  have pre : ProductionOptStage contract source checked.preCode := by
    by_cases same : before.p = row.preProgram
    · exact .ofIdentity contract (Option.some.inj ((same ▸ lowered).symm.trans checked.preLowered))
    · obtain ⟨checks⟩ := checked.pre same stages.pre
      exact ScalarPre.stage stages.pre checks lowered checked.preLowered outside
  obtain ⟨specProgram, specTable⟩ := row.speculation_preserves checked.speculate
  have specLowered : CoreToFullSsa.program row.specialized.p external = some checked.preCode :=
    specProgram.symm ▸ checked.preLowered
  have post : ProductionOptStage contract checked.preCode checked.resultCode := by
    by_cases same : row.specialized.p = after.p
    · exact .ofIdentity contract (Option.some.inj ((same ▸ specLowered).symm.trans checked.resultLowered))
    · obtain ⟨f, selected, checks⟩ := checked.post same
      obtain ⟨postChecks⟩ := checks stages.post
      exact .ofScalarPostStatic row.post selected specLowered checked.resultLowered outside
        (fun phases => post_execution_eq stages.post phases ▸ postChecks)
  refine ⟨⟨fun runtime valid => (pre.sound runtime valid).trans (post.sound runtime valid)⟩, ?_⟩
  rw [row.install]
  exact specTable

private theorem sweep_stage {contract : ProgramPassContract}
    {initial start last : opt.OptRun} {round : U32} {fi : Usize}
    {external : Exports} {source : Program}
    (history : History initial start round) {sweep : Sweep start round last fi}
    (phases : SweepHistory sweep) (lowered : CoreToFullSsa.program start.p external = some source)
    (outside : ScalarPost.ExternalWithoutCode external) (checked : StaticInput initial external) :
    ∃ code, CoreToFullSsa.program last.p external = some code ∧ ProductionOptStage contract source code ∧
      last.specs = start.specs := by
  induction phases with
  | start => exact ⟨source, lowered, .ofIdentity contract rfl, rfl⟩
  | @step _ _ _ _ prior inside row _ _ stages ih =>
    obtain ⟨mid, loweredMid, earlier, same⟩ := ih
    obtain ⟨checks⟩ := checked history prior inside row
    obtain ⟨step, saved⟩ := row_stage (contract := contract) row stages checks loweredMid outside
    exact ⟨checks.resultCode, checks.resultLowered,
      ⟨fun runtime valid => (earlier.sound runtime valid).trans (step.sound runtime valid)⟩,
      saved.trans same⟩

theorem stage_history_sound {contract : ProgramPassContract} {initial out : opt.OptRun} {round : U32}
    {external : Exports} {source : Program} {history : History initial out round} (stages : StageHistory history)
    (lowered : CoreToFullSsa.program initial.p external = some source)
    (outside : ScalarPost.ExternalWithoutCode external) (checked : StaticInput initial external)
    (initialSpecs : initial.specs.val = []) :
    ∃ code, CoreToFullSsa.program out.p external = some code ∧ ProductionOptStage contract source code ∧
      out.specs.val = [] := by
  induction stages with
  | start => exact ⟨source, lowered, .ofIdentity contract rfl, initialSpecs⟩
  | @step _ _ _ _ prior _ _ _ _ _ _ _ sweep finish ih =>
    obtain ⟨mid, loweredMid, earlier, specs⟩ := ih
    obtain ⟨code, loweredCode, roundStage, saved⟩ :=
      sweep_stage (contract := contract) prior sweep loweredMid outside checked
    obtain ⟨sameProgram, sameSpecs⟩ := end_round_empty_specs (saved.symm ▸ specs) finish
    exact ⟨code, sameProgram.symm ▸ loweredCode,
      ⟨fun runtime valid => (earlier.sound runtime valid).trans (roundStage.sound runtime valid)⟩,
      sameSpecs.symm ▸ saved.symm ▸ specs⟩

theorem history_stage {contract : ProgramPassContract} {initial out : opt.OptRun} {round : U32}
    {external : Exports} {source : Program} (history : History initial out round)
    (lowered : CoreToFullSsa.program initial.p external = some source)
    (outside : ScalarPost.ExternalWithoutCode external) (checked : StaticInput initial external)
    (initialSpecs : initial.specs.val = []) :
    ∃ code, CoreToFullSsa.program out.p external = some code ∧ ProductionOptStage contract source code ∧
      out.specs.val = [] :=
  stage_history_sound history.with_stages lowered outside checked initialSpecs

theorem finish_history_sound {contract : ProgramPassContract} {prepared last : opt.OptRun}
    {external : Exports} {source : Program} (history : FinishHistory prepared last)
    (lowered : CoreToFullSsa.program prepared.p external = some source)
    (outside : ScalarPost.ExternalWithoutCode external) (checked : StaticInput prepared external)
    (initialSpecs : prepared.specs.val = []) :
    ∃ code, CoreToFullSsa.program last.p external = some code ∧ ProductionOptStage contract source code := by
  rcases history with ⟨_, rfl⟩ | ⟨_, _, _, _, stages⟩
  · exact ⟨source, lowered, .ofIdentity contract rfl⟩
  · obtain ⟨code, loweredCode, stage, _⟩ :=
      stage_history_sound (contract := contract) stages lowered outside checked initialSpecs
    exact ⟨code, loweredCode, stage⟩

end BeamcProofs.Opt.Extracted.ScalarRounds
