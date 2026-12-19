import BeamcProofs.Opt.Extracted.ScalarRoundsExecution
import BeamcProofs.Opt.Extracted.ScalarPreStaticStage
import BeamcProofs.Opt.Extracted.ScalarPostStaticStage
import BeamcProofs.Opt.Extracted.SroaDualAbiStaticStage
import BeamcProofs.Opt.Extracted.ExportsKeptRounds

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
      opt.optimize_program_with_verify_loop prepared 0#u32 = ok last ∧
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

structure RowChecks (contract : ProgramPassContract) {round : U32} {before after : opt.OptRun} {fi : Usize}
    (row : Row round before after fi) (external : Exports) where
  preCode : Program
  resultCode : Program
  preLowered : CoreToFullSsa.program (funIndex := none) row.preProgram external = some preCode
  resultLowered : CoreToFullSsa.program (funIndex := none) after.p external = some resultCode
  pre : before.p ≠ row.preProgram → ∀ phases : ScalarPre.Execution before.p row.preProgram fi before.fx row.preFacts,
    ScalarPre.RecordedChecks contract phases external
  speculate : round = 1#u32 → NoLoopEdits row.preRun fi
  post : row.specialized.p ≠ after.p →
    ∀ phases : ScalarPost.Execution row.specialized.p after.p fi row.specialized.fx after.fx,
      ScalarPost.RecordedChecks phases external

/-- Check every row visited by the actual optimizer, with its current
program and facts. The checks do not mention runtime states or simulation. -/
def StaticInput (contract : ProgramPassContract) (initial : opt.OptRun) (external : Exports) : Prop :=
  ∀ {round : U32} {start before after : opt.OptRun} {fi : Usize},
    History initial start round → Sweep start round before fi →
    fi.val < before.p.functions.val.length →
    ∀ row : Row round before after fi, Nonempty (RowChecks contract row external)

private theorem row_stage {contract : ProgramPassContract}
    {round : U32} {before after : opt.OptRun} {fi : Usize} {external : Exports} {source : Program}
    (row : Row round before after fi) (stages : RowStages row) (checked : RowChecks contract row external)
    (lowered : CoreToFullSsa.program (funIndex := none) before.p external = some source)
    (outside : ScalarPost.ExternalWithoutCode external)
    (callees : FullPassSound.Fold.ExportsNotApplyUnder contract before.p) :
    ProductionOptStage contract source checked.resultCode ∧ after.specs = before.specs ∧
      FullPassSound.Fold.ExportsWithin after.p before.p := by
  have pre : ProductionOptStage contract source checked.preCode := by
    by_cases same : before.p = row.preProgram
    · exact .ofIdentity contract (Option.some.inj ((same ▸ lowered).symm.trans checked.preLowered))
    · exact (checked.pre same stages.pre).stage lowered checked.preLowered outside callees
  obtain ⟨specProgram, specTable⟩ := row.speculation_preserves checked.speculate
  have specLowered : CoreToFullSsa.program (funIndex := none) row.specialized.p external = some checked.preCode :=
    specProgram.symm ▸ checked.preLowered
  have post : ProductionOptStage contract checked.preCode checked.resultCode := by
    by_cases same : row.specialized.p = after.p
    · exact .ofIdentity contract (Option.some.inj ((same ▸ specLowered).symm.trans checked.resultLowered))
    · exact (checked.post same stages.post).stage specLowered checked.resultLowered outside
  refine ⟨⟨fun runtime valid => (pre.sound runtime valid).trans (post.sound runtime valid)⟩, ?_, ?_⟩
  · rw [row.install]
    exact specTable
  · exact (ExportsKept.scalar_post stages.post).trans
      ((FullPassSound.Fold.ExportsWithin.of_eq (congrArg ssa.SsaProgram.exports specProgram)).trans
        (ExportsKept.scalar_pre stages.pre))

private theorem sweep_stage {contract : ProgramPassContract}
    {initial start last : opt.OptRun} {round : U32} {fi : Usize}
    {external : Exports} {source : Program}
    (history : History initial start round) {sweep : Sweep start round last fi}
    (phases : SweepHistory sweep) (lowered : CoreToFullSsa.program (funIndex := none) start.p external = some source)
    (outside : ScalarPost.ExternalWithoutCode external) (checked : StaticInput contract initial external)
    (callees : FullPassSound.Fold.ExportsNotApplyUnder contract start.p) :
    ∃ code, CoreToFullSsa.program (funIndex := none) last.p external = some code ∧ ProductionOptStage contract source code ∧
      last.specs = start.specs ∧ FullPassSound.Fold.ExportsWithin last.p start.p := by
  induction phases with
  | start => exact ⟨source, lowered, .ofIdentity contract rfl, rfl, .refl _⟩
  | @step _ _ _ _ prior inside row _ _ stages ih =>
    obtain ⟨mid, loweredMid, earlier, same, kept⟩ := ih
    obtain ⟨checks⟩ := checked history prior inside row
    obtain ⟨step, saved, rowKept⟩ := row_stage (contract := contract) row stages checks loweredMid outside
      (FullPassSound.Fold.ExportsNotApplyUnder.within callees kept)
    exact ⟨checks.resultCode, checks.resultLowered,
      ⟨fun runtime valid => (earlier.sound runtime valid).trans (step.sound runtime valid)⟩,
      saved.trans same, rowKept.trans kept⟩

theorem stage_history_sound {contract : ProgramPassContract} {initial out : opt.OptRun} {round : U32}
    {external : Exports} {source : Program} {history : History initial out round} (stages : StageHistory history)
    (lowered : CoreToFullSsa.program (funIndex := none) initial.p external = some source)
    (outside : ScalarPost.ExternalWithoutCode external) (checked : StaticInput contract initial external)
    (initialSpecs : initial.specs.val = [])
    (callees : FullPassSound.Fold.ExportsNotApplyUnder contract initial.p) :
    ∃ code, CoreToFullSsa.program (funIndex := none) out.p external = some code ∧ ProductionOptStage contract source code ∧
      out.specs.val = [] ∧ FullPassSound.Fold.ExportsWithin out.p initial.p := by
  induction stages with
  | start => exact ⟨source, lowered, .ofIdentity contract rfl, initialSpecs, .refl _⟩
  | @step _ _ _ _ prior _ _ _ _ _ _ _ sweep finish ih =>
    obtain ⟨mid, loweredMid, earlier, specs, kept⟩ := ih
    obtain ⟨code, loweredCode, roundStage, saved, roundKept⟩ :=
      sweep_stage (contract := contract) prior sweep loweredMid outside checked
        (FullPassSound.Fold.ExportsNotApplyUnder.within callees kept)
    obtain ⟨sameProgram, sameSpecs⟩ := end_round_empty_specs (saved.symm ▸ specs) finish
    exact ⟨code, sameProgram.symm ▸ loweredCode,
      ⟨fun runtime valid => (earlier.sound runtime valid).trans (roundStage.sound runtime valid)⟩,
      sameSpecs.symm ▸ saved.symm ▸ specs,
      (FullPassSound.Fold.ExportsWithin.of_eq (congrArg ssa.SsaProgram.exports sameProgram)).trans
        (roundKept.trans kept)⟩

theorem history_stage {contract : ProgramPassContract} {initial out : opt.OptRun} {round : U32}
    {external : Exports} {source : Program} (history : History initial out round)
    (lowered : CoreToFullSsa.program (funIndex := none) initial.p external = some source)
    (outside : ScalarPost.ExternalWithoutCode external) (checked : StaticInput contract initial external)
    (initialSpecs : initial.specs.val = [])
    (callees : FullPassSound.Fold.ExportsNotApplyUnder contract initial.p) :
    ∃ code, CoreToFullSsa.program (funIndex := none) out.p external = some code ∧ ProductionOptStage contract source code ∧
      out.specs.val = [] := by
  obtain ⟨code, lowered, stage, specs, _⟩ :=
    stage_history_sound history.with_stages lowered outside checked initialSpecs callees
  exact ⟨code, lowered, stage, specs⟩

theorem finish_history_sound {contract : ProgramPassContract} {prepared last : opt.OptRun}
    {external : Exports} {source : Program} (history : FinishHistory prepared last)
    (lowered : CoreToFullSsa.program (funIndex := none) prepared.p external = some source)
    (outside : ScalarPost.ExternalWithoutCode external) (checked : StaticInput contract prepared external)
    (initialSpecs : prepared.specs.val = [])
    (callees : FullPassSound.Fold.ExportsNotApplyUnder contract prepared.p) :
    ∃ code, CoreToFullSsa.program (funIndex := none) last.p external = some code ∧ ProductionOptStage contract source code := by
  rcases history with ⟨_, rfl⟩ | ⟨_, _, _, _, stages⟩
  · exact ⟨source, lowered, .ofIdentity contract rfl⟩
  · obtain ⟨code, loweredCode, stage, _⟩ :=
      stage_history_sound (contract := contract) stages lowered outside checked initialSpecs callees
    exact ⟨code, loweredCode, stage⟩

end BeamcProofs.Opt.Extracted.ScalarRounds
