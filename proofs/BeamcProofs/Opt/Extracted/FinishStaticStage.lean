import BeamcProofs.Opt.Extracted.CleanupStaticStage
import BeamcProofs.Opt.Extracted.FinishExecution
import BeamcProofs.Opt.Extracted.FinishForwarding
import BeamcProofs.Opt.Extracted.ForwardStage
import BeamcProofs.Opt.Extracted.ScalarPreStaticStage
import BeamcProofs.Opt.FullPassSound.All12.AutoBoundary
import BeamcProofs.Opt.Extracted.ValidatedSteps

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.OptimizerPrefix

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

/-- Forwarding and rematerialization run during finish. The scalar-round
history records its own pre, speculation, post and end-round stages. -/
def FinishRowStages (f g : ssa.SsaFunction) : Prop :=
  ∃ cleaned rewritten count forwarded unrolled n u, ∃ (r : U32), ∃ intermediate,
    BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo f cleaned ∧
    BeamcProofs.Opt.Extracted.ValidatedSteps.ForwardsTo cleaned count rewritten ∧
    Nonempty (ForwardRewrite.Forwarding cleaned forwarded n) ∧
    opt.spec.unroll_counted forwarded = ok (u, unrolled) ∧
    BeamcProofs.Opt.Extracted.ValidatedSteps.StepOutcome opt.rewrite.remat_consts unrolled rewritten ∧
    n + u = ok intermediate ∧ intermediate + r = ok count ∧
    BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo rewritten g

inductive FinishSweepHistory {initial : ssa.SsaProgram} :
    {p : ssa.SsaProgram} → {i : Usize} → Finish.Sweep initial p i → Prop where
  | start : FinishSweepHistory Finish.Sweep.start
  | step {p i j f g} {prior : Finish.Sweep initial p i}
      {selected : p.functions.val[i.val]? = some f} {ran : (∃ st st', opt.finish_one f st = ok (g, st'))}
      {advance : i + 1#usize = ok j} (earlier : FinishSweepHistory prior)
      (stages : FinishRowStages f g) : FinishSweepHistory (Finish.Sweep.step prior selected ran advance)

private theorem finish_sweep_history {initial p : ssa.SsaProgram} {i : Usize}
    (sweep : Finish.Sweep initial p i) : FinishSweepHistory sweep := by
  induction sweep with
  | start => exact .start
  | step _ selected ran advance ih =>
    obtain ⟨cleaned, rewritten, count, first, forward, last⟩ := Pipeline.finish_one_stages ran
    obtain ⟨forwarded, unrolled, n, u, r, intermediate, edit, unroll, remat, added, total⟩ :=
      ForwardRewrite.production_stages forward
    exact .step (selected := selected) (ran := ran) (advance := advance) ih
      ⟨cleaned, rewritten, count, forwarded, unrolled, n, u, r, intermediate,
        first, forward, edit, unroll, remat, added, total, last⟩

/-- Record finish whether the final decision selects the optimized candidate
or falls back to the original program. -/
def FinishHistory (last : opt.OptRun) (original : ssa.SsaProgram)
    (plan : witness.ProgramWitness) (output : ssa.SsaProgram) (stats : opt.OptStats) : Prop :=
  (opt.skip last = ok true ∧ opt.opt_result last original true = ok (output, stats)) ∨
    ∃ (rows : Pipeline.RunResult) (flagged : opt.OptRun) (valid : Bool) (i : Usize)
      (sweep : Finish.Sweep last.p (Pipeline.resultProgram rows) i),
      opt.skip last = ok false ∧ opt.opt_finish_loop last 0#usize = ok rows ∧ FinishSweepHistory sweep ∧
      opt.opt_finish_flags (Pipeline.finishLoopRun rows) plan = ok flagged ∧
      opt.opt_verify_final flagged = ok valid ∧ opt.opt_result flagged original valid = ok (output, stats)

theorem finish_history_of_run {last : opt.OptRun} {original output : ssa.SsaProgram}
    {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.opt_finish last original plan = ok (output, stats)) :
    FinishHistory last original plan output stats := by
  unfold opt.opt_finish at ran
  obtain ⟨skip, tested, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases skip
  · simp only [Bool.false_eq_true, ite_false] at ran
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, swept, ran⟩ :=
      (bind_eq_ok _ _ _).mp ran
    obtain ⟨flagged, flags, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨valid, verified, result⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨i, history⟩ := Finish.sweep_of_run swept
    exact .inr ⟨_, flagged, valid, i, history, tested, swept, finish_sweep_history history,
      flags, verified, result⟩
  · simp only [ite_true] at ran
    exact .inl ⟨tested, ran⟩

end BeamcProofs.Opt.Extracted.OptimizerPrefix

namespace BeamcProofs.Opt.Extracted.Finish

open Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open Pipeline (replaceFunction)

structure RowChecks (p : ssa.SsaProgram) (i : Usize) (f cleaned g : ssa.SsaFunction)
    (external : Exports) (source : Program) where
  cleanedCode : Program
  resultCode : Program
  cleanedLowered : CoreToFullSsa.program (funIndex := none) (replaceFunction p i cleaned) external = some cleanedCode
  resultLowered : CoreToFullSsa.program (funIndex := none) (replaceFunction p i g) external = some resultCode
  checkedForward : FinishForwarding.StaticInput cleaned
  first : f ≠ cleaned → ∀ phases : Cleanup.ScheduledExecution f cleaned,
    Nonempty (Cleanup.ScheduledInput p i phases external source)
  last : cleaned ≠ g → ∀ phases : Cleanup.ScheduledExecution cleaned g,
    Nonempty (Cleanup.ScheduledInput (replaceFunction p i cleaned) i phases external cleanedCode)

/-- Each visited function has a checked no-edit forwarding scan and static
certificates for any cleanup rewrites. Inputs describe actual function rows
and lowerings, with no dynamic replay data. -/
def StaticInput (initial : opt.OptRun) (external : Exports) : Prop :=
  ∀ {p : ssa.SsaProgram} {i : Usize} {f cleaned forwarded g : ssa.SsaFunction} {n : U32},
    Sweep initial.p p i → p.functions.val[i.val]? = some f →
    BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo f cleaned →
    BeamcProofs.Opt.Extracted.ValidatedSteps.ForwardsTo cleaned n forwarded →
    BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo forwarded g →
    ∀ {source : Program}, CoreToFullSsa.program (funIndex := none) p external = some source →
    n = 0#u32 ∧ Nonempty (RowChecks p i f cleaned g external source)

/-- The two recorded cleanup boundaries enclose the exact forwarding
output. The intervening unrolling and rematerialization must leave it equal
to the forwarding output, whose stage follows from the production run and
the static facts of the cleaned function. -/
structure BranchRowChecks (p : ssa.SsaProgram) (i : Usize) (f cleaned rewritten g : ssa.SsaFunction)
    (external : Exports) (source : Program) where
  cleanedCode : Program
  forwardedCode : Program
  resultCode : Program
  cleanedLowered : CoreToFullSsa.program (funIndex := none) (replaceFunction p i cleaned) external = some cleanedCode
  forwardedLowered : CoreToFullSsa.program (funIndex := none) (replaceFunction p i rewritten) external = some forwardedCode
  resultLowered : CoreToFullSsa.program (funIndex := none) (replaceFunction p i g) external = some resultCode
  entries : Gvn.ReferenceExternalEntries (replaceFunction p i cleaned) external
  accepted : ssa.verify.verify_code cleaned = ok 0#u8
  fits : Gvn.instructionCount cleaned.blocks.val < 2 ^ 32
  edgesFit : ∀ graph, ssa.verify.build_segments cleaned = ok graph → graph.slist.val.length < 2 ^ 32
  blocksFit : cleaned.blocks.val.length < 2 ^ 32
  ids : Gvn.FunctionIds (replaceFunction p i cleaned)
  exported : Gvn.ExportArity (replaceFunction p i cleaned) cleanedCode cleaned
  first : f ≠ cleaned → ∀ phases : Cleanup.ScheduledExecution f cleaned,
    Nonempty (Cleanup.ScheduledInput p i phases external source)
  last : rewritten ≠ g → ∀ phases : Cleanup.ScheduledExecution rewritten g,
    Nonempty (Cleanup.ScheduledInput (replaceFunction p i rewritten) i phases external forwardedCode)

/-- Exact lowered programs around the recorded rematerialization and
the cleanup that follows it. The inserted literals and each operand
substitution have a checked local transfer; cleanup uses its production proof. -/
structure RematRowChecks (p : ssa.SsaProgram) (i : Usize) (f cleaned rewritten g : ssa.SsaFunction)
    (external : Exports) (source : Program) where
  cleanedCode : Program
  rematCode : Program
  resultCode : Program
  cleanedLowered : CoreToFullSsa.program (funIndex := none) (replaceFunction p i cleaned) external = some cleanedCode
  rematLowered : CoreToFullSsa.program (funIndex := none) (replaceFunction p i rewritten) external = some rematCode
  resultLowered : CoreToFullSsa.program (funIndex := none) (replaceFunction p i g) external = some resultCode
  remat : StaticCfg.Cfg cleanedCode rematCode
  first : f ≠ cleaned → ∀ phases : Cleanup.ScheduledExecution f cleaned,
    Nonempty (Cleanup.ScheduledInput p i phases external source)
  last : rewritten ≠ g → ∀ phases : Cleanup.ScheduledExecution rewritten g,
    Nonempty (Cleanup.ScheduledInput (replaceFunction p i rewritten) i phases external rematCode)

/-- Check each recorded row against the no-edit, forwarding, or
rematerialization proof at its actual pass boundaries. -/
def RecordedInput (initial : opt.OptRun) (external : Exports) : Prop :=
  ∀ {p : ssa.SsaProgram} {i : Usize}
    {f cleaned forwarded unrolled rewritten g : ssa.SsaFunction} {n unrolls copies count : U32},
    Sweep initial.p p i → p.functions.val[i.val]? = some f →
    BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo f cleaned →
    BeamcProofs.Opt.Extracted.ValidatedSteps.ForwardsTo cleaned count rewritten →
    ForwardRewrite.Forwarding cleaned forwarded n →
    opt.spec.unroll_counted forwarded = ok (unrolls, unrolled) →
    (opt.rewrite.remat_consts unrolled = ok (copies, rewritten) ∨
      (copies = 0#u32 ∧ rewritten = unrolled)) →
    BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo rewritten g →
    ∀ {source : Program}, CoreToFullSsa.program (funIndex := none) p external = some source →
    (count = 0#u32 ∧ Nonempty (RowChecks p i f cleaned g external source)) ∨
    (0#u32 < n ∧ forwarded = rewritten ∧
      Nonempty (BranchRowChecks p i f cleaned rewritten g external source)) ∨
    (0#u32 < copies ∧ cleaned = unrolled ∧
      Nonempty (RematRowChecks p i f cleaned rewritten g external source))

theorem StaticInput.recorded {initial : opt.OptRun} {external : Exports}
    (checked : StaticInput initial external) : RecordedInput initial external := by
  intro p i f cleaned forwarded unrolled rewritten g n unrolls copies count prior selected first forward edit unroll remat last source before
  exact .inl (checked prior selected first forward last before)

private theorem cleanup_stage {contract : ProgramPassContract} {p : ssa.SsaProgram}
    {i : Usize} {f g : ssa.SsaFunction} {external : Exports} {source target : Program}
    (selected : p.functions.val[i.val]? = some f) (ran : BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo f g)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p i g) external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : f ≠ g → ∀ phases : Cleanup.ScheduledExecution f g,
      Nonempty (Cleanup.ScheduledInput p i phases external source)) :
    ProductionOptStage contract source target := by
  by_cases same : f = g
  · subst g
    rw [Cleanup.replace_self selected, before] at after
    exact .ofIdentity contract (Option.some.inj after)
  · exact .ofScheduledCleanupStatic ran selected before after outside
      (fun phases => Classical.choice (checked same phases))

private theorem row_stage {contract : ProgramPassContract} {initial : opt.OptRun}
    {p : ssa.SsaProgram} {i : Usize} {f g : ssa.SsaFunction} {external : Exports} {source : Program}
    (prior : Sweep initial.p p i) (selected : p.functions.val[i.val]? = some f)
    (stages : OptimizerPrefix.FinishRowStages f g)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc) (checked : RecordedInput initial external) :
    ∃ target, CoreToFullSsa.program (funIndex := none) (replaceFunction p i g) external = some target ∧
      ProductionOptStage contract source target := by
  obtain ⟨cleaned, rewritten, count, forwarded, unrolled, n, unrolls, _, _,
    first, forward, ⟨edit⟩, unroll, outcome, _, _, last⟩ := stages
  obtain ⟨copies, remat⟩ := outcome.run_or_same
  rcases checked prior selected first forward edit unroll remat last before with
    ⟨rfl, ⟨row⟩⟩ | ⟨moved, same, ⟨row⟩⟩ | ⟨_, _, ⟨row⟩⟩
  · have same := FinishForwarding.unchanged forward row.checkedForward
    subst rewritten
    have firstStage : ProductionOptStage contract source row.cleanedCode :=
      cleanup_stage selected first before row.cleanedLowered outside row.first
    have after : CoreToFullSsa.program (funIndex := none) (replaceFunction (replaceFunction p i cleaned) i g) external =
        some row.resultCode := by
      rw [Cleanup.replace_twice]
      exact row.resultLowered
    have lastStage : ProductionOptStage contract row.cleanedCode row.resultCode :=
      cleanup_stage (Cleanup.replace_selected selected _) last row.cleanedLowered after outside row.last
    exact ⟨row.resultCode, row.resultLowered,
      ⟨fun runtime valid => (firstStage.sound runtime valid).trans (lastStage.sound runtime valid)⟩⟩
  · have firstStage : ProductionOptStage contract source row.cleanedCode :=
      cleanup_stage selected first before row.cleanedLowered outside row.first
    have after : CoreToFullSsa.program (funIndex := none) (replaceFunction (replaceFunction p i rewritten) i g) external =
        some row.resultCode := by
      rw [Cleanup.replace_twice]
      exact row.resultLowered
    have lastStage : ProductionOptStage contract row.forwardedCode row.resultCode :=
      cleanup_stage (Cleanup.replace_selected selected _) last row.forwardedLowered after outside row.last
    have forwardedStage : ProductionOptStage contract row.cleanedCode row.forwardedCode := by
      have after : CoreToFullSsa.program (funIndex := none)
          { replaceFunction p i cleaned with functions := (replaceFunction p i cleaned).functions.set i forwarded }
            external = some row.forwardedCode := by
        rw [same]
        change CoreToFullSsa.program (funIndex := none) (replaceFunction (replaceFunction p i cleaned) i rewritten) external = _
        rw [Cleanup.replace_twice]
        exact row.forwardedLowered
      exact ⟨fun runtime _ => ForwardAlias.forward_sound runtime edit moved
        (Cleanup.replace_selected selected _) row.cleanedLowered after row.entries row.accepted row.fits
        row.edgesFit row.blocksFit row.ids row.exported⟩
    exact ⟨row.resultCode, row.resultLowered, ⟨fun runtime valid =>
      (firstStage.sound runtime valid).trans
        ((forwardedStage.sound runtime valid).trans (lastStage.sound runtime valid))⟩⟩

  · have firstStage : ProductionOptStage contract source row.cleanedCode :=
      cleanup_stage selected first before row.cleanedLowered outside row.first
    have rematStage : ProductionOptStage contract row.cleanedCode row.rematCode :=
      row.remat.stage row.cleanedLowered row.rematLowered
    have after : CoreToFullSsa.program (funIndex := none) (replaceFunction (replaceFunction p i rewritten) i g) external =
        some row.resultCode := by
      rw [Cleanup.replace_twice]
      exact row.resultLowered
    have lastStage : ProductionOptStage contract row.rematCode row.resultCode :=
      cleanup_stage (Cleanup.replace_selected selected _) last row.rematLowered after outside row.last
    exact ⟨row.resultCode, row.resultLowered, ⟨fun runtime valid =>
      (firstStage.sound runtime valid).trans
        ((rematStage.sound runtime valid).trans (lastStage.sound runtime valid))⟩⟩

private theorem sweep_stage {contract : ProgramPassContract} {initial : opt.OptRun}
    {p : ssa.SsaProgram} {i : Usize} {external : Exports} {source : Program}
    {sweep : Sweep initial.p p i} (history : OptimizerPrefix.FinishSweepHistory sweep)
    (before : CoreToFullSsa.program (funIndex := none) initial.p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc) (checked : RecordedInput initial external) :
    ∃ target, CoreToFullSsa.program (funIndex := none) p external = some target ∧ ProductionOptStage contract source target := by
  induction history with
  | start => exact ⟨source, before, .ofIdentity contract rfl⟩
  | @step _ _ _ _ _ prior selected _ _ _ stages ih =>
    obtain ⟨mid, lowered, earlier⟩ := ih
    obtain ⟨target, after, step⟩ := row_stage (contract := contract) prior selected stages lowered outside checked
    exact ⟨target, after, ⟨fun runtime valid => (earlier.sound runtime valid).trans (step.sound runtime valid)⟩⟩

theorem stage_from_history {contract : ProgramPassContract} {run : opt.OptRun}
    {plan : witness.ProgramWitness} {original output : ssa.SsaProgram} {stats : opt.OptStats}
    {external : Exports} {source initial target : Program}
    (history : OptimizerPrefix.FinishHistory run original plan output stats)
    (before : CoreToFullSsa.program (funIndex := none) original external = some source)
    (atFinish : CoreToFullSsa.program (funIndex := none) run.p external = some initial)
    (after : CoreToFullSsa.program (funIndex := none) output external = some target)
    (earlier : ProductionOptStage contract source initial)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : RecordedInput run external) : ProductionOptStage contract source target := by
  rcases history with ⟨_, result⟩ | ⟨rows, flagged, _, _, _, _, _, swept, flags, _, result⟩
  · rcases result_selected result with rfl | ⟨rfl, _⟩
    · exact .ofIdentity contract (Option.some.inj (before.symm.trans after))
    · have same := Option.some.inj (atFinish.symm.trans after)
      exact same ▸ earlier
  · rcases result_selected result with rfl | ⟨rfl, _⟩
    · exact .ofIdentity contract (Option.some.inj (before.symm.trans after))
    · obtain ⟨code, lowering, later⟩ := sweep_stage (contract := contract) swept atFinish outside checked
      rw [sweep_program rows, flags_preserve_lowering flags external, after] at lowering
      cases Option.some.inj lowering
      exact ⟨fun runtime valid => (earlier.sound runtime valid).trans (later.sound runtime valid)⟩

theorem stage {contract : ProgramPassContract} {run : opt.OptRun} {plan : witness.ProgramWitness}
    {original output : ssa.SsaProgram} {stats : opt.OptStats} {external : Exports}
    {source initial target : Program}
    (ran : opt.opt_finish run original plan = ok (output, stats))
    (before : CoreToFullSsa.program (funIndex := none) original external = some source)
    (atFinish : CoreToFullSsa.program (funIndex := none) run.p external = some initial)
    (after : CoreToFullSsa.program (funIndex := none) output external = some target)
    (earlier : ProductionOptStage contract source initial)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : StaticInput run external) : ProductionOptStage contract source target :=
  stage_from_history (OptimizerPrefix.finish_history_of_run ran) before atFinish after earlier outside checked.recorded

end BeamcProofs.Opt.Extracted.Finish
