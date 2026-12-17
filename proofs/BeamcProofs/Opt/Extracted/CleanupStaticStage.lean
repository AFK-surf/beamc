import BeamcProofs.Opt.Extracted.DceStage
import BeamcProofs.Opt.Extracted.MergeBlocksStage
import BeamcProofs.Opt.Extracted.PipelineFunction
import BeamcProofs.Opt.Extracted.RemoveUnreachableDriver
import BeamcProofs.Opt.Extracted.ScheduleArithmetic
import BeamcProofs.Opt.Extracted.ValidatedSteps
import BeamcProofs.Opt.Preserve.PruneUses
import BeamcProofs.Opt.Preserve.MergePreserve
import BeamcProofs.Opt.Preserve.DceFacts

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.Cleanup

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa FullPassSound Gvn Dce
open Pipeline (replaceFunction)

/-- Every successful production cleanup runs these phases in this order. -/
structure Execution (input output : ssa.SsaFunction) where
  firstPrune : ssa.SsaFunction
  merged : ssa.SsaFunction
  secondPrune : ssa.SsaFunction
  firstSweep : ssa.SsaFunction
  merges : U32
  pruneFirst : opt.rewrite.remove_unreachable input = ok firstPrune
  merge : opt.rewrite.merge_blocks firstPrune = ok (merges, merged)
  pruneSecond : opt.rewrite.remove_unreachable merged = ok secondPrune
  sweepFirst : opt.rewrite.dce secondPrune = ok firstSweep
  sweepSecond : opt.rewrite.dce firstSweep = ok output

theorem execution {input output : ssa.SsaFunction}
    (run : opt.rewrite.cleanup input = ok output) : Nonempty (Execution input output) := by
  unfold opt.rewrite.cleanup at run
  obtain ⟨firstPrune, pruneFirst, rest⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨merges, merged⟩, merge, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨secondPrune, pruneSecond, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨firstSweep, sweepFirst, sweepSecond⟩ := (bind_eq_ok _ _ _).mp rest
  exact ⟨⟨firstPrune, merged, secondPrune, firstSweep, merges,
    pruneFirst, merge, pruneSecond, sweepFirst, sweepSecond⟩⟩

/-- `cleanup_then_schedule` is the cleanup followed by the (validated) adjacent-arithmetic
scheduler: unvalidated, kept, or accepted by the Route B validator (`ValidatedSteps`). -/
structure ScheduledExecution (input output : ssa.SsaFunction) where
  cleaned : ssa.SsaFunction
  cleanup : opt.rewrite.cleanup input = ok cleaned
  schedule : ValidatedSteps.StepOutcome opt.rewrite.schedule_coalesce_adjacent_arith cleaned output

theorem scheduled_execution {input output : ssa.SsaFunction}
    (run : ValidatedSteps.CleansTo input output) :
    Nonempty (ScheduledExecution input output) := by
  obtain ⟨st, st', run⟩ := run
  unfold opt.rewrite.cleanup_then_schedule at run
  obtain ⟨cleaned, cleanup, rest⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨swaps, result, st1⟩, schedule, saved⟩ := (bind_eq_ok _ _ _).mp rest
  have same := Result.ok_injective saved
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  exact ⟨⟨cleaned, cleanup, ValidatedSteps.schedule_validated_outcome schedule⟩⟩

/-- The scheduler step after the cleanup has no candidate in these instruction rows. This
tests the actual production eligibility predicate on each instruction. -/
def NoSchedulableArithmetic (f : ssa.SsaFunction) : Prop :=
  ∀ row ∈ f.blocks.val, ∀ instruction ∈ row.instrs.val, ∀ candidate,
    opt.rewrite.is_pure_arith_side_eq f instruction ≠ ok (some candidate)

theorem schedule_unchanged {f output : ssa.SsaFunction} {count : U32}
    (checked : NoSchedulableArithmetic f)
    (run : opt.rewrite.schedule_coalesce_adjacent_arith f = ok (count, output)) :
    output = f := by
  have history := ScheduleArithmetic.schedule_history run
  clear run
  induction history with
  | refl => rfl
  | tail _ step ih =>
    rw [ih] at step
    obtain ⟨edit⟩ := step
    exact (checked edit.block (List.mem_of_getElem? edit.blockAt) edit.left
      (List.mem_of_getElem? edit.leftAt) _ edit.leftArith).elim

theorem replace_self {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    (selected : p.functions.val[fi.val]? = some f) : replaceFunction p fi f = p := by
  unfold replaceFunction
  obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp selected
  have same : p.functions.set fi f = p.functions := by
    apply alloc.vec.Vec.ext
    rw [alloc.vec.Vec.set_val_eq, ← found, List.set_getElem_self inside]
  rw [same]

theorem replace_selected {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    (selected : p.functions.val[fi.val]? = some f) (g : ssa.SsaFunction) :
    (replaceFunction p fi g).functions.val[fi.val]? = some g := by
  simp only [replaceFunction, alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1]

theorem replace_twice (p : ssa.SsaProgram) (fi : Usize) (f g : ssa.SsaFunction) :
    replaceFunction (replaceFunction p fi f) fi g = replaceFunction p fi g := by
  unfold replaceFunction
  congr 1
  apply alloc.vec.Vec.ext
  simp [alloc.vec.Vec.set_val_eq, List.set_set]

/-- The non-verifier facts a prune needs. -/
structure PruneFrame (p : ssa.SsaProgram) (f : ssa.SsaFunction) : Prop where
  ids : FunctionIds p
  noClosureCreation : ∀ row ∈ f.blocks.val, TcoConcrete.blockMakeFuns row = []

/-- The non-verifier facts a merge needs. -/
structure MergeFrame (p : ssa.SsaProgram) (f : ssa.SsaFunction) (source : Program) : Prop where
  ids : FunctionIds p
  exported : ExportArity p source f

/-- The non-verifier facts a sweep needs. -/
structure SweepFrame (p q : ssa.SsaProgram) (fi : Usize) (source : Program) : Prop where
  input : ∀ run : DceExecution p q fi, Dce.StaticFrame run source

/-- The lowerings and per-phase frames of an actual cleanup run: everything but the verifier
facts of its input. An unchanged phase needs only the corresponding lowering equality. -/
structure StaticFrame (p : ssa.SsaProgram) (fi : Usize) {f output : ssa.SsaFunction}
    (stages : Execution f output) (external : Exports) (source : Program) where
  prunedCode : Program
  mergedCode : Program
  prunedAgainCode : Program
  firstSweepCode : Program
  lastSweepCode : Program
  prunedLowered : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi stages.firstPrune) external = some prunedCode
  mergedLowered : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi stages.merged) external = some mergedCode
  prunedAgainLowered : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi stages.secondPrune) external = some prunedAgainCode
  firstSweepLowered : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi stages.firstSweep) external = some firstSweepCode
  lastSweepLowered : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi output) external = some lastSweepCode
  firstPrune : f ≠ stages.firstPrune → PruneFrame p f
  merge : stages.firstPrune ≠ stages.merged →
    MergeFrame (replaceFunction p fi stages.firstPrune) stages.firstPrune prunedCode
  secondPrune : stages.merged ≠ stages.secondPrune →
    PruneFrame (replaceFunction p fi stages.merged) stages.merged
  firstSweep : stages.secondPrune ≠ stages.firstSweep →
    SweepFrame (replaceFunction p fi stages.secondPrune) (replaceFunction p fi stages.firstSweep) fi
      prunedAgainCode
  secondSweep : stages.firstSweep ≠ output →
    SweepFrame (replaceFunction p fi stages.firstSweep) (replaceFunction p fi output) fi
      firstSweepCode

/-- Static data for the programs encountered by the actual cleanup run.
The verifier facts are required of the cleanup's input only; every later phase gets them
from the preservation lemmas (`prune_preserves`, `prune_reachable`, `merge_preserves`,
`dce_preserves`). The facts are asked for even when no phase changes the function (the
per-phase checks they replace were each conditional on their phase changing it); an
unchanged run needs only the lowering equalities otherwise. -/
structure StaticInput (p : ssa.SsaProgram) (fi : Usize) {f output : ssa.SsaFunction}
    (stages : Execution f output) (external : Exports) (source : Program)
    extends StaticFrame p fi stages external source where
  facts : BeamcProofs.Opt.Preserve.VerifiedFacts f
  /-- Not yet established at runtime: an open premise. -/
  rows : BeamcProofs.Opt.Preserve.RowsFit f.blocks.val

/-- Route B validator soundness at one function-replacing step (the open premise LV3 will
discharge): if the validator accepted `g` for `f`, replacing `f` by `g` in `p` is a production
stage under every contract. -/
def ValidatedStep (p : ssa.SsaProgram) (fi : Usize) (f g : ssa.SsaFunction) (external : Exports) :
    Prop :=
  opt_verify.validate_same_cfg f g = ok opt_verify.VALID →
    ∀ (contract : ProgramPassContract) (mid target : Program),
      CoreToFullSsa.program (funIndex := none) (replaceFunction p fi f) external = some mid →
      CoreToFullSsa.program (funIndex := none) (replaceFunction p fi g) external = some target →
      ProductionOptStageR contract mid target

/-- An unchanged step needs no validator. -/
theorem ValidatedStep.refl (p : ssa.SsaProgram) (fi : Usize) (f : ssa.SsaFunction)
    (external : Exports) : ValidatedStep p fi f f external :=
  fun _ contract _ _ mid target => .ofIdentity contract (Option.some.inj (mid.symm.trans target))

/-- The lowerings and frames of an actual `cleanup_then_schedule` run: the cleanup's static
frame and the scheduler premise. `noSchedule` is the former in-cleanup scheduler premise, now
stated at the explicit scheduler step (Route B M1b replaces it by the validated scheduler). -/
structure ScheduledFrame (p : ssa.SsaProgram) (fi : Usize) {f output : ssa.SsaFunction}
    (run : ScheduledExecution f output) (external : Exports) (source : Program) where
  cleanup : ∀ phases : Execution f run.cleaned, StaticFrame p fi phases external source
  noSchedule : NoSchedulableArithmetic run.cleaned
  /-- [O] Route B validator soundness (LV3): an output the validator accepted refines the
  scheduler's input. -/
  validated : ValidatedStep p fi run.cleaned output external

/-- Static data of an actual `cleanup_then_schedule` run: the cleanup's static input and the
scheduler premise (as in `ScheduledFrame`). -/
structure ScheduledInput (p : ssa.SsaProgram) (fi : Usize) {f output : ssa.SsaFunction}
    (run : ScheduledExecution f output) (external : Exports) (source : Program) where
  cleanup : ∀ phases : Execution f run.cleaned, StaticInput p fi phases external source
  noSchedule : NoSchedulableArithmetic run.cleaned
  /-- [O] Route B validator soundness (LV3), as in `ScheduledFrame.validated`. -/
  validated : ValidatedStep p fi run.cleaned output external

/-- Build the scheduled data from a known cleanup result and the scheduler premise on it. -/
noncomputable def ScheduledInput.ofCleanup {p : ssa.SsaProgram} {fi : Usize} {f g output : ssa.SsaFunction}
    {external : Exports} {source : Program} (steps : ScheduledExecution f output)
    (core : opt.rewrite.cleanup f = ok g)
    (data : ∀ phases : Execution f g, StaticInput p fi phases external source)
    (noSchedule : NoSchedulableArithmetic g) (same : output = g) :
    ScheduledInput p fi steps external source := by
  rcases steps with ⟨cleaned, cleanup, schedule⟩
  cases Result.ok_injective (cleanup.symm.trans core)
  subst same
  exact ⟨data, noSchedule, ValidatedStep.refl p fi _ external⟩

private theorem prune_stage {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f g : ssa.SsaFunction} {external : Exports}
    {source target : Program} (selected : p.functions.val[fi.val]? = some f)
    (run : opt.rewrite.remove_unreachable f = ok g)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi g) external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (facts : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (checked : f ≠ g → PruneFrame p f) : ProductionOptStageR contract source target := by
  by_cases same : f = g
  · subst g
    rw [replace_self selected, before] at after
    exact .ofIdentity contract (Option.some.inj after)
  · have domain := checked same
    refine .ofRemoveUnreachableVerified run selected rfl before after facts domain.ids
      (outside _) ?_
    intro _ _ _ _ creator
    obtain ⟨row, member, found⟩ := List.mem_flatMap.mp creator
    rw [domain.noClosureCreation row member] at found
    cases found

private theorem merge_stage {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f g : ssa.SsaFunction} {count : U32} {external : Exports}
    {source target : Program} (selected : p.functions.val[fi.val]? = some f)
    (run : opt.rewrite.merge_blocks f = ok (count, g))
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi g) external = some target)
    (entries : ReferenceExternalEntries p external)
    (facts : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (rows : BeamcProofs.Opt.Preserve.RowsFit f.blocks.val)
    (checked : f ≠ g → MergeFrame p f source) : ProductionOptStageR contract source target := by
  by_cases same : f = g
  · subst g
    rw [replace_self selected, before] at after
    exact .ofIdentity contract (Option.some.inj after)
  · have domain := checked same
    exact .ofMergeBlocksVerified run selected rfl before after entries facts
      (BeamcProofs.Opt.Preserve.so_instr_sum_lt rows)
      (fun _ built => BeamcProofs.Opt.Preserve.build_segments_slist_lt built) domain.ids domain.exported

private theorem sweep_stage {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f g : ssa.SsaFunction} {external : Exports}
    {source target : Program} (selected : p.functions.val[fi.val]? = some f)
    (run : opt.rewrite.dce f = ok g)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi g) external = some target)
    (entries : ReferenceExternalEntries p external)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (facts : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (rows : BeamcProofs.Opt.Preserve.RowsFit f.blocks.val)
    (checked : f ≠ g → SweepFrame p (replaceFunction p fi g) fi source) :
    ProductionOptStageR contract source target := by
  by_cases same : f = g
  · subst g
    rw [replace_self selected, before] at after
    exact .ofIdentity contract (Option.some.inj after)
  · have domain := checked same
    have entry := List.getElem?_eq_getElem facts.struct.1.1
    obtain ⟨actual⟩ := dce_execution selected entry run
    have original : actual.original = f := Option.some.inj (actual.sourceAt.symm.trans selected)
    obtain ⟨loweredTarget, lowered, stage⟩ := ProductionOptStageR.ofDceVerified (contract := contract)
      actual before entries ((domain.input actual).toInput (original ▸ facts) (original ▸ rows))
    have exportsFixed : actual.edit.pcLayout.exports external = external := by
      funext m n arity
      unfold PcLayout.exports
      cases found : external m n arity with
      | function pc => exact (outside m n arity pc found).elim
      | _ => rfl
    rw [exportsFixed] at lowered
    cases Option.some.inj (after.symm.trans lowered)
    exact stage

end BeamcProofs.Opt.Extracted.Cleanup

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa Extracted Gvn
open Pipeline (replaceFunction)

/-- Compose the whole-program certificates for the phases of a single
extracted cleanup execution. -/
theorem ProductionOptStageR.ofCleanupExecution {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f output : ssa.SsaFunction}
    {external : Exports} {source target : Program}
    (phases : Cleanup.Execution f output)
    (selected : p.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi output) external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (data : Cleanup.StaticInput p fi phases external source) :
    ProductionOptStageR contract source target := by
  have entries {core : ssa.SsaProgram} : ReferenceExternalEntries core external :=
    fun m n a pc found => (outside m n a pc found).elim
  -- the verifier facts of every phase's input, from the cleanup's input
  obtain ⟨h1, rows1⟩ := BeamcProofs.Opt.Preserve.prune_preserves data.facts data.rows phases.pruneFirst
  have reach1 := BeamcProofs.Opt.Preserve.prune_reachable data.facts data.rows phases.pruneFirst
  obtain ⟨h2, rows2⟩ := BeamcProofs.Opt.Preserve.merge_preserves h1 rows1 reach1 phases.merge
  obtain ⟨h3, rows3⟩ := BeamcProofs.Opt.Preserve.prune_preserves h2 rows2 phases.pruneSecond
  have h4 := BeamcProofs.Opt.Preserve.dce_preserves h3 rows3 phases.sweepFirst
  have rows4 := BeamcProofs.Opt.Preserve.dce_rows_of_run h3 rows3 phases.sweepFirst
  have first : ProductionOptStageR contract source data.prunedCode :=
    Cleanup.prune_stage selected phases.pruneFirst before data.prunedLowered outside data.facts
      data.firstPrune
  have second : ProductionOptStageR contract data.prunedCode data.mergedCode :=
    Cleanup.merge_stage (Cleanup.replace_selected selected _) phases.merge data.prunedLowered
      (by rw [Cleanup.replace_twice]; exact data.mergedLowered) entries h1 rows1
      data.merge
  have third : ProductionOptStageR contract data.mergedCode data.prunedAgainCode :=
    Cleanup.prune_stage (Cleanup.replace_selected selected _) phases.pruneSecond data.mergedLowered
      (by rw [Cleanup.replace_twice]; exact data.prunedAgainLowered) outside h2 data.secondPrune
  have fourth : ProductionOptStageR contract data.prunedAgainCode data.firstSweepCode :=
    Cleanup.sweep_stage (Cleanup.replace_selected selected _) phases.sweepFirst data.prunedAgainLowered
      (by rw [Cleanup.replace_twice]; exact data.firstSweepLowered) entries outside h3 rows3
      (by rw [Cleanup.replace_twice]; exact data.firstSweep)
  have fifth : ProductionOptStageR contract data.firstSweepCode data.lastSweepCode :=
    Cleanup.sweep_stage (Cleanup.replace_selected selected _) phases.sweepSecond data.firstSweepLowered
      (by rw [Cleanup.replace_twice]; exact data.lastSweepLowered) entries outside h4 rows4
      (by rw [Cleanup.replace_twice]; exact data.secondSweep)
  rw [data.lastSweepLowered] at after
  cases Option.some.inj after
  exact first.trans (second.trans (third.trans (fourth.trans fifth)))

/-- Extract the cleanup phases from the supplied successful production run. -/
theorem ProductionOptStageR.ofCleanupStatic {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f output : ssa.SsaFunction}
    {external : Exports} {source target : Program}
    (run : opt.rewrite.cleanup f = ok output)
    (selected : p.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi output) external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : ∀ phases : Cleanup.Execution f output, Cleanup.StaticInput p fi phases external source) :
    ProductionOptStageR contract source target := by
  obtain ⟨phases⟩ := Cleanup.execution run
  exact .ofCleanupExecution phases selected before after outside (checked phases)

/-- A cleanup followed by the explicit scheduler step, which is inert on the checked
instruction domain. -/
theorem ProductionOptStageR.ofScheduledCleanupExecution {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f output : ssa.SsaFunction}
    {external : Exports} {source target : Program}
    (steps : Cleanup.ScheduledExecution f output)
    (selected : p.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi output) external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (data : Cleanup.ScheduledInput p fi steps external source) :
    ProductionOptStageR contract source target := by
  obtain ⟨phases⟩ := Cleanup.execution steps.cleanup
  have input := data.cleanup phases
  have first : ProductionOptStageR contract source input.lastSweepCode :=
    .ofCleanupExecution phases selected before input.lastSweepLowered outside input
  rcases steps.schedule with ⟨_, scheduled⟩ | same | ⟨_, _, valid⟩
  · have same := Cleanup.schedule_unchanged data.noSchedule scheduled
    rw [same, input.lastSweepLowered] at after
    cases Option.some.inj after
    exact first
  · rw [same, input.lastSweepLowered] at after
    cases Option.some.inj after
    exact first
  · exact first.trans (data.validated valid contract _ _ input.lastSweepLowered after)

/-- Extract the cleanup and scheduler steps from the supplied successful production run. -/
theorem ProductionOptStageR.ofScheduledCleanupStatic {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f output : ssa.SsaFunction}
    {external : Exports} {source target : Program}
    (run : ValidatedSteps.CleansTo f output)
    (selected : p.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi output) external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : ∀ run : Cleanup.ScheduledExecution f output,
      Cleanup.ScheduledInput p fi run external source) :
    ProductionOptStageR contract source target := by
  obtain ⟨steps⟩ := Cleanup.scheduled_execution run
  exact .ofScheduledCleanupExecution steps selected before after outside (checked steps)

theorem ProductionOptStage.ofCleanupExecution {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f output : ssa.SsaFunction}
    {external : Exports} {source target : Program}
    (phases : Cleanup.Execution f output)
    (selected : p.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi output) external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (data : Cleanup.StaticInput p fi phases external source) :
    ProductionOptStage contract source target :=
  (ProductionOptStageR.ofCleanupExecution phases selected before after outside data).toProductionOptStage

theorem ProductionOptStage.ofCleanupStatic {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f output : ssa.SsaFunction}
    {external : Exports} {source target : Program}
    (run : opt.rewrite.cleanup f = ok output)
    (selected : p.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi output) external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : ∀ phases : Cleanup.Execution f output, Cleanup.StaticInput p fi phases external source) :
    ProductionOptStage contract source target :=
  (ProductionOptStageR.ofCleanupStatic run selected before after outside checked).toProductionOptStage

theorem ProductionOptStage.ofScheduledCleanupExecution {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f output : ssa.SsaFunction}
    {external : Exports} {source target : Program}
    (steps : Cleanup.ScheduledExecution f output)
    (selected : p.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi output) external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (data : Cleanup.ScheduledInput p fi steps external source) :
    ProductionOptStage contract source target :=
  (ProductionOptStageR.ofScheduledCleanupExecution steps selected before after outside data).toProductionOptStage


theorem ProductionOptStage.ofScheduledCleanupStatic {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f output : ssa.SsaFunction}
    {external : Exports} {source target : Program}
    (run : ValidatedSteps.CleansTo f output)
    (selected : p.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p fi output) external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : ∀ run : Cleanup.ScheduledExecution f output,
      Cleanup.ScheduledInput p fi run external source) :
    ProductionOptStage contract source target :=
  (ProductionOptStageR.ofScheduledCleanupStatic run selected before after outside checked).toProductionOptStage

end BeamcProofs.Opt.FullPassSound
