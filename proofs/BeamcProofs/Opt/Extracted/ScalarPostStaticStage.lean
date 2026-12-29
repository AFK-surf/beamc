import BeamcProofs.Opt.Extracted.ScalarPostExecution
import BeamcProofs.Opt.Extracted.CleanupStaticStage
import BeamcProofs.Opt.Preserve.CleanupFacts
import BeamcProofs.Opt.Extracted.GvnStage
import BeamcProofs.Opt.Extracted.PeepholeStage
import BeamcProofs.Opt.Extracted.LicmStage
import BeamcProofs.Opt.Extracted.SinkLiteralInputs
import BeamcProofs.Opt.Extracted.ValidatedSteps

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.ScalarPost

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound Gvn Licm Fold
open Pipeline (replaceFunction)

abbrev ExternalWithoutCode (external : Exports) : Prop :=
  ∀ m n a pc, external m n a ≠ .function pc

private theorem fixed_exports {external : Exports}
    (outside : ExternalWithoutCode external) (layout : PcLayout) :
    layout.exports external = external := by
  funext m n a
  unfold PcLayout.exports
  cases found : external m n a with
  | function pc => exact (outside m n a pc found).elim
  | _ => rfl

private theorem external_entries {p : ssa.SsaProgram} {external : Exports}
    (outside : ExternalWithoutCode external) : ReferenceExternalEntries p external :=
  fun m n a pc found => (outside m n a pc found).elim

private theorem unchanged {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {external : Exports} {source target : Program}
    (same : p = q) (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target) :
    ProductionOptStage contract source target := by
  subst q
  exact .ofIdentity contract (Option.some.inj (before.symm.trans after))

structure PeepholeChecks (p q : ssa.SsaProgram) (fi : Usize)
    (f : ssa.SsaFunction) (facts next : opt.facts.Facts) : Prop where
  closures : Dce.checkClosureDeclarations p q = true
  input : ∀ run : PeepholeExecution p q fi facts next, run.original = f → PeepholeStaticInput run

/-- The non-verifier premise of sink. Its verifier facts come from the second cleanup's input
through `cleanup_then_schedule_preserves`. -/
structure SinkChecks (f : ssa.SsaFunction) : Prop where
  literals : SinkLayout.RawLiteralBoxInputs f

/-- Structural checks and successful lowerings for the intermediate CoreSSA
programs returned by the driver. Identical writes need no edit certificate. -/
structure StaticInput {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (phases : Execution p q fi facts next) (f : ssa.SsaFunction) (external : Exports) where
  peeledCode : Program
  numberedCode : Program
  firstCleanCode : Program
  hoistedCode : Program
  secondCleanCode : Program
  peeledLowered : CoreToFullSsa.program (funIndex := none) phases.peeled external = some peeledCode
  numberedLowered : CoreToFullSsa.program (funIndex := none) phases.numbered external = some numberedCode
  firstCleanLowered : CoreToFullSsa.program (funIndex := none)
    (replaceFunction phases.numbered fi phases.firstClean) external = some firstCleanCode
  hoistedLowered : CoreToFullSsa.program (funIndex := none) phases.hoisted external = some hoistedCode
  secondCleanLowered : CoreToFullSsa.program (funIndex := none)
    (replaceFunction phases.hoisted fi phases.secondClean) external = some secondCleanCode
  peephole : p ≠ phases.peeled → PeepholeChecks p phases.peeled fi f facts phases.peeledFacts
  gvn : phases.peeled ≠ phases.numbered → FullPassSound.Gvn.VerifiedInput phases.peeled fi
  cleanupFirst : phases.beforeFirst ≠ phases.firstClean →
    ∀ run : Cleanup.ScheduledExecution phases.beforeFirst phases.firstClean,
      Cleanup.ScheduledInput phases.numbered fi run external numberedCode
  licm : replaceFunction phases.numbered fi phases.firstClean ≠ phases.hoisted →
    StaticHoistRounds fi (replaceFunction phases.numbered fi phases.firstClean) phases.refreshedFacts
      (production_licm_rounds phases.licm)
  /-- The verifier facts of the second cleanup's input (the LICM output), needed when the second
  cleanup or sink changes the function; they serve both (sink through `cleanup_then_schedule_preserves`).
  The `RowsFit` half is not yet established at runtime: an open premise. Deriving this field
  needs a LICM preservation lemma for both halves (`VerifiedFacts` and `RowsFit`, per round) and
  a `RowsFit` source for the LICM input: `HoistRoundDomain.checked` (row 13) gives only
  `verify_code`. -/
  second : phases.beforeSecond ≠ phases.secondClean ∨ phases.secondClean ≠ phases.sunk →
    BeamcProofs.Opt.Preserve.VerifiedFacts phases.beforeSecond ∧
      BeamcProofs.Opt.Preserve.RowsFit phases.beforeSecond.blocks.val
  cleanupSecond : phases.beforeSecond ≠ phases.secondClean →
    ∀ run : Cleanup.ScheduledExecution phases.beforeSecond phases.secondClean,
      Cleanup.ScheduledFrame phases.hoisted fi run external hoistedCode
  sink : phases.secondClean ≠ phases.sunk → SinkChecks phases.secondClean

private theorem peephole_stage {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {external : Exports} {source target : Program}
    (selected : p.functions.val[fi.val]? = some f)
    (run : opt.fold.peephole p fi facts = ok (q, next))
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (outside : ExternalWithoutCode external)
    (checked : p ≠ q → PeepholeChecks p q fi f facts next) :
    ProductionOptStage contract source target := by
  by_cases same : p = q
  · exact unchanged same before after
  · obtain ⟨actual⟩ := peephole_execution run
    obtain ⟨coordinates⟩ := actual.coordinates
    have original := Option.some.inj (actual.originalAt.symm.trans selected)
    have checks := checked same
    exact .ofPeepholeVerified actual coordinates before
      ((fixed_exports outside coordinates.layout).symm ▸ after) (external_entries outside)
      checks.closures (checks.input actual original)

private theorem cleanup_stage {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f g : ssa.SsaFunction} {external : Exports}
    {source target : Program} (selected : p.functions.val[fi.val]? = some f)
    (run : BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo f g)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi g) external = some target)
    (outside : ExternalWithoutCode external)
    (checked : f ≠ g → ∀ phases : Cleanup.ScheduledExecution f g,
      Cleanup.ScheduledInput p fi phases external source) :
    ProductionOptStage contract source target := by
  by_cases same : f = g
  · subst g
    exact unchanged (Cleanup.replace_self selected).symm before after
  · exact .ofScheduledCleanupStatic run selected before after outside (checked same)

/-- With code-free external resolution each actual LICM round lowers with
the same resolver, even when it relocates internal export entry points. -/
private theorem licm_rounds_stage {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {rounds : HoistRounds fi p facts q next} {external : Exports} {source : Program}
    (outside : ExternalWithoutCode external)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (checked : StaticHoistRounds fi p facts rounds) :
    ∃ target, CoreToFullSsa.program (funIndex := none) q external = some target ∧ ProductionOptStage contract source target := by
  induction checked with
  | start => exact ⟨source, before, .ofIdentity contract rfl⟩
  | @trivialPhis a _ _ _ _ _ sourceAt step domain ih =>
    obtain ⟨middle, lowered, prior⟩ := ih
    have entries := external_entries (p := a) outside
    obtain ⟨layout, target, _, _, afterOut, _, _, stage⟩ :=
      step.full_step (contract := contract) sourceAt domain lowered entries
    rw [fixed_exports outside] at afterOut
    exact ⟨target, afterOut, ⟨fun runtime valid => (prior.sound runtime valid).trans
      (stage.toProductionOptStage.sound runtime valid)⟩⟩
  | @hoist a _ _ _ _ _ round domain constants ih =>
    obtain ⟨middle, lowered, prior⟩ := ih
    obtain ⟨target, ⟨linked⟩⟩ :=
      round.reference_lowering lowered domain.checked domain.instructionsFit domain.rowsFit
    obtain ⟨rows⟩ := linked.retained domain.instructionsFit domain.rowsFit
    obtain ⟨insertion⟩ := linked.insertion domain.checked domain.instructionsFit domain.rowsFit
    have entries := external_entries (p := a) outside
    have quiet : HoistRoundSilence round := constants.silence
    have applied := linked.programPass_apply insertion rows domain entries quiet
    have stage : ProductionOptStage contract middle target :=
      applied ▸ ProductionOptStage.ofProgramPass contract
        (linked.programPass insertion rows domain entries quiet) middle
    have lowerTarget := linked.lowerTarget
    rw [fixed_exports outside] at lowerTarget
    exact ⟨target, lowerTarget, ⟨fun runtime valid => (prior.sound runtime valid).trans
      (stage.sound runtime valid)⟩⟩

private theorem sink_stage {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {f g : ssa.SsaFunction} {count : U32}
    {external : Exports} {source target : Program}
    (selected : p.functions.val[fi.val]? = some f)
    (run : opt.sink.sink_boxes f = ok (count, g)) (saved : q = replaceFunction p fi g)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (outside : ExternalWithoutCode external)
    (verified : f ≠ g → BeamcProofs.Opt.Preserve.VerifiedFacts f ∧
      BeamcProofs.Opt.Preserve.RowsFit f.blocks.val)
    (checked : f ≠ g → SinkChecks f) :
    ProductionOptStage contract source target := by
  by_cases same : f = g
  · subst g
    exact unchanged ((saved.trans (Cleanup.replace_self selected)).symm) before after
  · have checks := checked same
    obtain ⟨facts, rows⟩ := verified same
    exact .ofSinkRawLiteralInputs run selected saved before after (external_entries outside)
      facts (BeamcProofs.Opt.Preserve.so_instr_sum_lt rows)
      (fun _ built => BeamcProofs.Opt.Preserve.build_segments_slist_lt built) checks.literals

/-- The recorded post-pass writes the result of a positive GVN edit.
The endpoints establish the net code of the phases surrounding GVN. -/
structure GvnOnly {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (phases : Execution p q fi facts next) : Prop where
  removed : 0#u32 < phases.removed
  before : phases.peeled = p
  after : phases.numbered = q
  verified : FullPassSound.Gvn.VerifiedInput phases.peeled fi

/-- Check the real GVN equation using the row's two boundary lowerings. -/
theorem GvnOnly.stage {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {phases : Execution p q fi facts next} (checked : GvnOnly phases)
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (outside : ExternalWithoutCode external) :
    ProductionOptStage contract source target :=
  .ofGvnVerified phases.gvn checked.verified (checked.before.symm ▸ before)
    (checked.after.symm ▸ after) outside

/-- The endpoints of a recorded post-pass can agree with the input and
output of a positive LICM edit. Its candidates retain their verified checks. -/
structure LicmOnly {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (phases : Execution p q fi facts next) : Prop where
  moved : 0#u32 < phases.moved
  before : replaceFunction phases.numbered fi phases.firstClean = p
  after : phases.hoisted = q
  verified : StaticHoistRounds fi (replaceFunction phases.numbered fi phases.firstClean)
    phases.refreshedFacts (production_licm_rounds phases.licm)

theorem LicmOnly.stage {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {phases : Execution p q fi facts next} (checked : LicmOnly phases)
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (outside : ExternalWithoutCode external) : ProductionOptStage contract source target := by
  obtain ⟨code, lowered, stage⟩ := licm_rounds_stage (contract := contract)
    outside (checked.before.symm ▸ before) checked.verified
  exact Option.some.inj (lowered.symm.trans (checked.after.symm ▸ after)) ▸ stage

/-- Compose the six post-pass phases recorded for the selected slot. -/
theorem stage {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {external : Exports} {source target : Program}
    (phases : Execution p q fi facts next)
    (selected : p.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (outside : ExternalWithoutCode external)
    (checks : StaticInput phases f external) :
    ProductionOptStage contract source target := by
  have peeled : ProductionOptStage contract source checks.peeledCode :=
    peephole_stage selected phases.peephole before checks.peeledLowered outside checks.peephole
  have numbered : ProductionOptStage contract checks.peeledCode checks.numberedCode := by
    by_cases same : phases.peeled = phases.numbered
    · exact unchanged same checks.peeledLowered checks.numberedLowered
    · exact .ofGvnVerified phases.gvn (checks.gvn same) checks.peeledLowered checks.numberedLowered outside
  have cleanedFirst : ProductionOptStage contract checks.numberedCode checks.firstCleanCode :=
    cleanup_stage phases.firstSelected phases.cleanupFirst checks.numberedLowered
      checks.firstCleanLowered outside checks.cleanupFirst
  have hoisted : ProductionOptStage contract checks.firstCleanCode checks.hoistedCode := by
    by_cases same : replaceFunction phases.numbered fi phases.firstClean = phases.hoisted
    · exact unchanged same checks.firstCleanLowered checks.hoistedLowered
    · obtain ⟨code, lowered, stage⟩ := licm_rounds_stage outside checks.firstCleanLowered (checks.licm same)
      exact Option.some.inj (lowered.symm.trans checks.hoistedLowered) ▸ stage
  have cleanedSecond : ProductionOptStage contract checks.hoistedCode checks.secondCleanCode :=
    cleanup_stage phases.secondSelected phases.cleanupSecond checks.hoistedLowered
      checks.secondCleanLowered outside fun same run =>
        { cleanup := fun phases =>
            { toStaticFrame := (checks.cleanupSecond same run).cleanup phases
              facts := (checks.second (.inl same)).1
              rows := (checks.second (.inl same)).2 }
          noSchedule := (checks.cleanupSecond same run).noSchedule
          validated := (checks.cleanupSecond same run).validated }
  have sunk : ProductionOptStage contract checks.secondCleanCode target :=
    sink_stage phases.sinkSelected phases.sink phases.result checks.secondCleanLowered after outside
      (fun moved => BeamcProofs.Opt.Preserve.cleanup_then_schedule_preserves (checks.second (.inr moved)).1
        (checks.second (.inr moved)).2 phases.cleanupSecond) checks.sink
  exact ⟨fun runtime valid => (peeled.sound runtime valid).trans ((numbered.sound runtime valid).trans
    ((cleanedFirst.sound runtime valid).trans ((hoisted.sound runtime valid).trans
      ((cleanedSecond.sound runtime valid).trans (sunk.sound runtime valid)))))⟩

/-- Use a recorded edit at the endpoints or certify each phase of the
recorded post-pass. -/
inductive RecordedChecks {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (phases : Execution p q fi facts next) (external : Exports) : Prop where
  | gvn (checked : GvnOnly phases)
  | licm (checked : LicmOnly phases)
  | full {f : ssa.SsaFunction} (selected : p.functions.val[fi.val]? = some f)
      (checked : StaticInput phases f external)

theorem RecordedChecks.stage {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {phases : Execution p q fi facts next} {external : Exports}
    (checked : RecordedChecks phases external) {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (outside : ExternalWithoutCode external) : ProductionOptStage contract source target := by
  cases checked with
  | gvn domain => exact domain.stage before after outside
  | licm domain => exact domain.stage before after outside
  | full selected domain => exact ScalarPost.stage phases selected before after outside domain

end BeamcProofs.Opt.Extracted.ScalarPost

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted ScalarPost

/-- Recover and certify the phases of a standalone production post-pass. -/
theorem ProductionOptStage.ofScalarPostStatic {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {stats finalStats : opt.OptStats} {external : Exports} {source target : Program}
    (run : opt.scalar_post p facts fi stats = ok (q, next, finalStats))
    (selected : p.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (outside : ExternalWithoutCode external)
    (checked : ∀ phases : Execution p q fi facts next, StaticInput phases f external) :
    ProductionOptStage contract source target := by
  obtain ⟨phases⟩ := execution run
  exact ScalarPost.stage phases selected before after outside (checked phases)

end BeamcProofs.Opt.FullPassSound
