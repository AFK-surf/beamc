import BeamcProofs.Opt.Extracted.InlineTcoExecution
import BeamcProofs.Opt.Extracted.TcoDriver
import BeamcProofs.Opt.Extracted.BsmVerifiedStatic
import BeamcProofs.Opt.Extracted.CleanupStaticStage
import BeamcProofs.Opt.Extracted.ScalarPreStaticStage

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.InlineTco

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound Gvn
open Pipeline (replaceFunction)

def Row.CleanupStages {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (row : Row p q fi facts next) : Prop :=
  (0#u32 < row.starts ∧ Nonempty (Cleanup.ScheduledExecution row.hoisted row.resultFunction)) ∨
    (¬0#u32 < row.starts ∧ row.resultFunction = row.hoisted)

theorem Row.cleanup_stages {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (row : Row p q fi facts next) : row.CleanupStages := by
  rcases row.cleanup with ⟨changed, executed⟩ | unchanged
  · exact .inl ⟨changed, Cleanup.scheduled_execution executed⟩
  · exact .inr unchanged

/-- Each TCO slot retains the hoist and conditional cleanup phases that ran. -/
inductive StageHistory {initial : opt.OptRun} :
    {last : opt.OptRun} → {index : Usize} → History initial last index → Prop where
  | start : StageHistory History.start
  | step {before : opt.OptRun} {fi nextIndex : Usize} {p : ssa.SsaProgram}
      {facts : opt.facts.Facts} {stats : opt.OptStats}
      {prior : History initial before fi} {inBounds : fi.val < before.p.functions.val.length}
      {run : opt.tco_one before.p before.fx fi before.st = ok (p, facts, stats)}
      {advance : fi + 1#usize = ok nextIndex}
      (earlier : StageHistory prior) (row : Row before.p p fi before.fx facts)
      (cleanup : row.CleanupStages) : StageHistory (History.step prior inBounds run advance)

theorem History.with_stages {initial last : opt.OptRun} {index : Usize}
    (history : History initial last index) : StageHistory history := by
  induction history with
  | start => exact .start
  | step _ inBounds actual advance ih =>
    obtain ⟨row⟩ := row_of_run actual
    exact .step (inBounds := inBounds) (run := actual) (advance := advance) ih row row.cleanup_stages

structure Execution (initial out : opt.OptRun) where
  last : opt.OptRun
  index : Usize
  history : History initial last index
  stages : StageHistory history
  finalProgram : last.p = out.p
  inlinePhase : (opt.skip initial = ok true ∧ out = initial) ∨
    (opt.skip initial = ok false ∧ opt.opt_inline initial = ok initial)

theorem execution_of_run {initial out : opt.OptRun} (keys : CheckedKeys initial)
    (run : opt.opt_inline_tco initial = ok out) : Nonempty (Execution initial out) := by
  obtain ⟨last, index, history, finalProgram⟩ := history_of_run keys run
  refine ⟨⟨last, index, history, history.with_stages, finalProgram, ?_⟩⟩
  unfold opt.opt_inline_tco at run
  obtain ⟨skipped, checked, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases skipped
  · simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨inlined, actual, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    exact .inr ⟨checked, inline_unchanged_of_checked keys actual ▸ actual⟩
  · simp only [ite_true] at run
    exact .inl ⟨checked, (ok_injective run).symm⟩

/-- TCO enters the actual post-inline program. The retained proof records
the reached inline outcome and the TCO rows from the same invocation. -/
structure RecordedExecution (initial out : opt.OptRun) where
  start : opt.OptRun
  last : opt.OptRun
  index : Usize
  inlinePhase : ReachedTco initial start
  history : History start last index
  stages : StageHistory history
  finalProgram : last.p = out.p

theorem recorded_execution_of_run {initial out : opt.OptRun}
    (ran : opt.opt_inline_tco initial = ok out) : Nonempty (RecordedExecution initial out) := by
  obtain ⟨start, last, i, reached, history, final⟩ := recorded_history_of_run ran
  exact ⟨⟨start, last, i, reached, history, history.with_stages, final⟩⟩

/-- Source checks for the function at any slot selected by the TCO sweep. -/
structure TailChecks (p : ssa.SsaProgram) (fi : Usize) : Prop where
  verified : ∀ f, p.functions.val[fi.val]? = some f → ssa.verify.verify_code f = ok 0#u8
  instructionsFit : ∀ f, p.functions.val[fi.val]? = some f →
    (f.blocks.val.map (fun row => row.instrs.val.length)).sum < 2 ^ 32
  ids : FunctionIds p
  arity : ∀ m n a id, (CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = some id →
    id.val = fi.val → ∀ f, p.functions.val[fi.val]? = some f → a = f.param_types.val.length
  valuesFit : ∀ f entry, p.functions.val[fi.val]? = some f → f.blocks.val[0]? = some entry →
    f.val_types.val.length + entry.params.val.length ≤ U32.max
  boxed : ∀ f, p.functions.val[fi.val]? = some f → f.conv = .Boxed

structure HoistChecks (p : ssa.SsaProgram) (fi : Usize) (f g : ssa.SsaFunction) : Prop where
  verified : ssa.verify.verify_code f = ok 0#u8
  instructionsFit : (f.blocks.val.map (fun row => row.instrs.val.length)).sum < 2 ^ 32
  unique : Bsm.SsaUniqueDef f
  startTypes : ∀ (b : Nat) (row : ssa.SsaBlock) (j : Nat)
      (dsts args : alloc.vec.Vec ssa.ValId) (fail : ssa.BlockId) (res param : ssa.ValId),
    f.blocks.val[b]? = some row →
    row.instrs.val[j]? = some (.Prim dsts .BsStartMatch args (some fail)) →
    dsts.val[0]? = some res → args.val[0]? = some param →
    f.val_types.val[res.val]? = some .Term ∧ f.val_types.val[param.val]? = some .Term
  nonDefsFit : ∀ (b : Nat) (row : ssa.SsaBlock), f.blocks.val[b]? = some row →
    (row.instrs.val.filter (fun instr => (Bsm.allInstrDests instr).isEmpty)).length + 2 ≤ 2 ^ 31
  room : Bsm.HoistRoom g
  ids : FunctionIds p
  arity : ∀ m n a id, (CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = some id →
    id.val = fi.val → a = f.param_types.val.length

structure RowChecks {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (row : Row p q fi facts next) (external : Exports) where
  resumedCode : Program
  convertedCode : Program
  hoistedCode : Program
  resultCode : Program
  resumedLowered : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi row.resumed) external = some resumedCode
  convertedLowered : CoreToFullSsa.program (funIndex := none) row.converted external = some convertedCode
  hoistedLowered :
    CoreToFullSsa.program (funIndex := none) (replaceFunction row.converted fi row.hoisted) external = some hoistedCode
  resultLowered : CoreToFullSsa.program (funIndex := none) q external = some resultCode
  /-- `bsm::resume_known_starts` (a `BsStartMatch` on a value that is a match context on every
  execution is that value and never fails, spec `Prim.eval .bsStartMatch`) is assumed to preserve
  the program: a named premise, row 19 of `Top.OptimizerInputs`. -/
  resume : row.original ≠ row.resumed → ∀ {contract : ProgramPassContract} {source : Program},
    CoreToFullSsa.program (funIndex := none) p external = some source → ProductionOptStage contract source resumedCode
  tail : replaceFunction p fi row.resumed ≠ row.converted → TailChecks (replaceFunction p fi row.resumed) fi
  hoist : row.beforeHoist ≠ row.hoisted → HoistChecks row.converted fi row.beforeHoist row.hoisted
  cleanup : row.hoisted ≠ row.resultFunction →
    ∀ phases : Cleanup.ScheduledExecution row.hoisted row.resultFunction,
      Cleanup.ScheduledInput (replaceFunction row.converted fi row.hoisted) fi phases external hoistedCode

/-- Static checks refer to a slot the production sweep actually visits and a
row unpacked from that invocation's result. -/
def StaticInput (initial : opt.OptRun) (external : Exports) : Prop :=
  ∀ {before : opt.OptRun} {fi : Usize} {p : ssa.SsaProgram}
    {facts : opt.facts.Facts} {stats : opt.OptStats},
    History initial before fi →
    fi.val < before.p.functions.val.length →
    opt.tco_one before.p before.fx fi before.st = ok (p, facts, stats) →
    ∀ row : Row before.p p fi before.fx facts, Nonempty (RowChecks row external)

/-- Static checks for the accepted inline sweep. The lowered result matches
the source through local rows, and each accepted call jumps into a renamed
copy of its callee whose returns jump to the caller's resumption. -/
structure AcceptedInline (initial start : opt.OptRun) (external : Exports) (source : Program) where
  count : initial.st.inlined < start.st.inlined
  code : Program
  lowered : CoreToFullSsa.program (funIndex := none) start.p external = some code
  rows : StaticCfg.Cfg source code

def RecordedInlineInput (initial : opt.OptRun) (external : Exports) : Prop :=
  ∀ {start : opt.OptRun} {source : Program},
    opt.opt_inline initial = ok start → CoreToFullSsa.program (funIndex := none) initial.p external = some source →
    start.p = initial.p ∨ Nonempty (AcceptedInline initial start external source)

def RecordedTcoInput (initial : opt.OptRun) (external : Exports) : Prop :=
  ∀ {start : opt.OptRun}, ReachedTco initial start → StaticInput start external

inductive CheckMode where
  | unchanged
  | recorded

def CheckMode.inlineInput : CheckMode → opt.OptRun → Exports → Prop
  | .unchanged => fun initial _ => CheckedKeys initial
  | .recorded => RecordedInlineInput

def CheckMode.tcoInput : CheckMode → opt.OptRun → Exports → Prop
  | .unchanged => StaticInput
  | .recorded => RecordedTcoInput

theorem CheckedKeys.recorded {initial : opt.OptRun} {external : Exports}
    (keys : CheckedKeys initial) : RecordedInlineInput initial external :=
  fun ran _ => .inl (congrArg opt.OptRun.p (inline_unchanged_of_checked keys ran))

theorem StaticInput.recorded {initial : opt.OptRun} {external : Exports}
    (checked : StaticInput initial external) (keys : CheckedKeys initial) :
    RecordedTcoInput initial external := by
  intro start reached
  have unchanged : start = initial := by
    rcases reached with ⟨_, same⟩ | ⟨_, ran⟩
    · exact same
    · exact inline_unchanged_of_checked keys ran
  subst start
  exact @checked

private theorem same_lowering {contract : ProgramPassContract} {p : ssa.SsaProgram}
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) p external = some target) :
    ProductionOptStage contract source target :=
  .ofIdentity contract (Option.some.inj (before.symm.trans after))

private theorem row_stage {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {external : Exports} {source : Program}
    (row : Row p q fi facts next) (cleanupStages : row.CleanupStages)
    (checks : RowChecks row external)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc) :
    ProductionOptStage contract source checks.resultCode := by
  have resume : ProductionOptStage contract source checks.resumedCode := by
    by_cases same : row.original = row.resumed
    · have sameProgram : replaceFunction p fi row.resumed = p := by
        rw [← same, Cleanup.replace_self row.read]
      have lowered := checks.resumedLowered
      rw [sameProgram] at lowered
      exact same_lowering before lowered
    · exact checks.resume same before
  have tail : ProductionOptStage contract checks.resumedCode checks.convertedCode := by
    by_cases same : replaceFunction p fi row.resumed = row.converted
    · exact same_lowering (same ▸ checks.resumedLowered) checks.convertedLowered
    · have domain := checks.tail same
      exact .ofNativeTcoVerified row.tco checks.resumedLowered checks.convertedLowered domain.verified
        domain.instructionsFit domain.ids domain.arity (fun f _ => outside f.mod_atom.val) domain.valuesFit
        (fun f _ selected entry => verified_entry_nodup (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify (domain.verified f selected))
          (domain.instructionsFit f selected) (by rwa [List.head?_eq_getElem?]))
        domain.boxed
  have hoist : ProductionOptStage contract checks.convertedCode checks.hoistedCode := by
    by_cases same : row.beforeHoist = row.hoisted
    · have sameProgram : replaceFunction row.converted fi row.hoisted = row.converted := by
        rw [← same, Cleanup.replace_self row.selected]
      exact same_lowering (sameProgram.symm ▸ checks.convertedLowered) checks.hoistedLowered
    · have domain := checks.hoist same
      exact .ofBsmVerifiedStatic row.selected row.hoist checks.convertedLowered checks.hoistedLowered
        domain.verified domain.instructionsFit domain.unique domain.startTypes domain.nonDefsFit
        domain.room domain.ids domain.arity (outside row.beforeHoist.mod_atom.val)
  have cleanup : ProductionOptStage contract checks.hoistedCode checks.resultCode := by
    by_cases same : row.hoisted = row.resultFunction
    · have sameProgram := row.output.trans (congrArg (replaceFunction row.converted fi) same.symm)
      exact same_lowering checks.hoistedLowered (sameProgram ▸ checks.resultLowered)
    · rcases cleanupStages with ⟨_, ⟨phases⟩⟩ | ⟨_, notRun⟩
      · refine .ofScheduledCleanupExecution phases (Cleanup.replace_selected row.selected _) checks.hoistedLowered
          ?_ outside (checks.cleanup same phases)
        rw [Cleanup.replace_twice, ← row.output]
        exact checks.resultLowered
      · exact (same notRun.symm).elim
  exact ⟨fun runtime valid => (resume.sound runtime valid).trans ((tail.sound runtime valid).trans
    ((hoist.sound runtime valid).trans (cleanup.sound runtime valid)))⟩

theorem stage_history_sound {contract : ProgramPassContract}
    {initial last : opt.OptRun} {fi : Usize} {external : Exports} {source : Program}
    {history : History initial last fi} (stages : StageHistory history)
    (before : CoreToFullSsa.program (funIndex := none) initial.p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : StaticInput initial external) :
    ∃ code, CoreToFullSsa.program (funIndex := none) last.p external = some code ∧ ProductionOptStage contract source code := by
  induction stages with
  | start => exact ⟨source, before, .ofIdentity contract rfl⟩
  | @step _ _ _ _ _ _ prior inBounds actual _ _ row cleanup ih =>
    obtain ⟨middle, lowered, earlier⟩ := ih
    obtain ⟨checks⟩ := checked prior inBounds actual row
    have next := row_stage (contract := contract) row cleanup checks lowered outside
    exact ⟨checks.resultCode, checks.resultLowered,
      ⟨fun runtime valid => (earlier.sound runtime valid).trans (next.sound runtime valid)⟩⟩

theorem history_stage {contract : ProgramPassContract}
    {initial last : opt.OptRun} {fi : Usize} {external : Exports} {source : Program}
    (history : History initial last fi)
    (before : CoreToFullSsa.program (funIndex := none) initial.p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : StaticInput initial external) :
    ∃ code, CoreToFullSsa.program (funIndex := none) last.p external = some code ∧ ProductionOptStage contract source code :=
  stage_history_sound history.with_stages before outside checked

end BeamcProofs.Opt.Extracted.InlineTco

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted

theorem ProductionOptStage.ofInlineTcoExecution {contract : ProgramPassContract}
    {initial out : opt.OptRun} {external : Exports} {source target : Program}
    (execution : InlineTco.Execution initial out)
    (before : CoreToFullSsa.program (funIndex := none) initial.p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) out.p external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : InlineTco.StaticInput initial external) :
    ProductionOptStage contract source target := by
  obtain ⟨_, lowered, stage⟩ :=
    InlineTco.stage_history_sound (contract := contract) execution.stages before outside checked
  rw [execution.finalProgram, after] at lowered
  cases Option.some.inj lowered
  exact stage

/-- Compose the checked inline result with the recorded TCO sweep. -/
theorem ProductionOptStage.ofRecordedInlineTcoExecution {contract : ProgramPassContract}
    {initial out : opt.OptRun} {external : Exports} {source target : Program}
    (execution : InlineTco.RecordedExecution initial out)
    (before : CoreToFullSsa.program (funIndex := none) initial.p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) out.p external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (inlineChecks : InlineTco.RecordedInlineInput initial external)
    (tcoChecks : InlineTco.RecordedTcoInput initial external) :
    ProductionOptStage contract source target := by
  have phase : ∃ middle, CoreToFullSsa.program (funIndex := none) execution.start.p external = some middle ∧
      ProductionOptStage contract source middle := by
    rcases execution.inlinePhase with ⟨_, same⟩ | ⟨_, ran⟩
    · exact ⟨source, same.symm ▸ before, .ofIdentity contract rfl⟩
    · rcases inlineChecks ran before with same | accepted
      · exact ⟨source, same.symm ▸ before, .ofIdentity contract rfl⟩
      · obtain ⟨accepted⟩ := accepted
        exact ⟨accepted.code, accepted.lowered, accepted.rows.stage before accepted.lowered⟩
  obtain ⟨middle, lowered, inlined⟩ := phase
  obtain ⟨_, finished, tco⟩ := InlineTco.stage_history_sound (contract := contract) execution.stages
    lowered outside (tcoChecks execution.inlinePhase)
  rw [execution.finalProgram, after] at finished
  cases Option.some.inj finished
  exact ⟨fun runtime valid => (inlined.sound runtime valid).trans (tco.sound runtime valid)⟩

/-- Certify the combined driver when the inline sweep accepts no edits.
The production loop may rewrite any number of functions via TCO, BSM hoisting
and conditional cleanup. Its epilogue changes only optimizer metadata. -/
theorem ProductionOptStage.ofOptInlineTcoStatic {contract : ProgramPassContract}
    {initial out : opt.OptRun} {external : Exports} {source target : Program}
    (run : opt.opt_inline_tco initial = ok out)
    (keys : InlineTco.CheckedKeys initial)
    (before : CoreToFullSsa.program (funIndex := none) initial.p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) out.p external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : InlineTco.StaticInput initial external) :
    ProductionOptStage contract source target := by
  obtain ⟨execution⟩ := InlineTco.execution_of_run keys run
  exact .ofInlineTcoExecution execution before after outside checked

end BeamcProofs.Opt.FullPassSound
