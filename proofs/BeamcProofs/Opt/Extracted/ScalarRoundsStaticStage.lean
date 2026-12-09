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

private theorem row_stage {contract : ProgramPassContract}
    {round : U32} {before after : opt.OptRun} {fi : Usize} {external : Exports} {source : Program}
    (row : Row round before after fi) (checked : RowChecks row external)
    (lowered : CoreToFullSsa.program before.p external = some source)
    (outside : ScalarPost.ExternalWithoutCode external) :
    ProductionOptStage contract source checked.resultCode ∧ after.specs = before.specs := by
  have pre : ProductionOptStage contract source checked.preCode := by
    by_cases same : before.p = row.preProgram
    · exact .ofIdentity contract (Option.some.inj ((same ▸ lowered).symm.trans checked.preLowered))
    · obtain ⟨phases⟩ := ScalarPre.execution row.pre
      obtain ⟨checks⟩ := checked.pre same phases
      exact ScalarPre.stage phases checks lowered checked.preLowered outside
  obtain ⟨specProgram, specTable⟩ := row.speculation_preserves checked.speculate
  have specLowered : CoreToFullSsa.program row.specialized.p external = some checked.preCode :=
    specProgram.symm ▸ checked.preLowered
  have post : ProductionOptStage contract checked.preCode checked.resultCode := by
    by_cases same : row.specialized.p = after.p
    · exact .ofIdentity contract (Option.some.inj ((same ▸ specLowered).symm.trans checked.resultLowered))
    · obtain ⟨f, selected, checks⟩ := checked.post same
      exact .ofScalarPostStatic row.post selected specLowered checked.resultLowered outside
        (fun phases => Classical.choice (checks phases))
  refine ⟨⟨fun runtime valid => (pre.sound runtime valid).trans (post.sound runtime valid)⟩, ?_⟩
  rw [row.install]
  exact specTable

private theorem sweep_stage {contract : ProgramPassContract}
    {initial start last : opt.OptRun} {round : U32} {fi : Usize}
    {external : Exports} {source : Program}
    (history : History initial start round) (sweep : Sweep start round last fi)
    (lowered : CoreToFullSsa.program start.p external = some source)
    (outside : ScalarPost.ExternalWithoutCode external) (checked : StaticInput initial external) :
    ∃ code, CoreToFullSsa.program last.p external = some code ∧ ProductionOptStage contract source code ∧
      last.specs = start.specs := by
  induction sweep with
  | start => exact ⟨source, lowered, .ofIdentity contract rfl, rfl⟩
  | step prior inside row _ ih =>
    obtain ⟨mid, loweredMid, earlier, same⟩ := ih
    obtain ⟨checks⟩ := checked history prior inside row
    obtain ⟨step, saved⟩ := row_stage (contract := contract) row checks loweredMid outside
    exact ⟨checks.resultCode, checks.resultLowered,
      ⟨fun runtime valid => (earlier.sound runtime valid).trans (step.sound runtime valid)⟩,
      saved.trans same⟩

theorem history_stage {contract : ProgramPassContract} {initial out : opt.OptRun} {round : U32}
    {external : Exports} {source : Program} (history : History initial out round)
    (lowered : CoreToFullSsa.program initial.p external = some source)
    (outside : ScalarPost.ExternalWithoutCode external) (checked : StaticInput initial external)
    (initialSpecs : initial.specs.val = []) :
    ∃ code, CoreToFullSsa.program out.p external = some code ∧ ProductionOptStage contract source code ∧
      out.specs.val = [] := by
  induction history with
  | start => exact ⟨source, lowered, .ofIdentity contract rfl, initialSpecs⟩
  | step prior _ executed _ ih =>
    obtain ⟨mid, loweredMid, earlier, specs⟩ := ih
    obtain ⟨_, _, sweep, finish⟩ := round_execution executed
    obtain ⟨code, loweredCode, roundStage, saved⟩ :=
      sweep_stage (contract := contract) prior sweep loweredMid outside checked
    obtain ⟨sameProgram, sameSpecs⟩ := end_round_empty_specs (saved.symm ▸ specs) finish
    exact ⟨code, sameProgram.symm ▸ loweredCode,
      ⟨fun runtime valid => (earlier.sound runtime valid).trans (roundStage.sound runtime valid)⟩,
      sameSpecs.symm ▸ saved.symm ▸ specs⟩

end BeamcProofs.Opt.Extracted.ScalarRounds
