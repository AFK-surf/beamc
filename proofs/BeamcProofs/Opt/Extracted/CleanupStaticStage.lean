import BeamcProofs.Opt.Extracted.DceStage
import BeamcProofs.Opt.Extracted.MergeBlocksStage
import BeamcProofs.Opt.Extracted.PipelineFunction
import BeamcProofs.Opt.Extracted.RemoveUnreachableDriver
import BeamcProofs.Opt.Extracted.ScheduleArithmetic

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
  secondSweep : ssa.SsaFunction
  merges : U32
  swaps : U32
  pruneFirst : opt.rewrite.remove_unreachable input = ok firstPrune
  merge : opt.rewrite.merge_blocks firstPrune = ok (merges, merged)
  pruneSecond : opt.rewrite.remove_unreachable merged = ok secondPrune
  sweepFirst : opt.rewrite.dce secondPrune = ok firstSweep
  sweepSecond : opt.rewrite.dce firstSweep = ok secondSweep
  schedule : opt.rewrite.schedule_coalesce_adjacent_arith secondSweep = ok (swaps, output)

theorem execution {input output : ssa.SsaFunction}
    (run : opt.rewrite.cleanup input = ok output) : Nonempty (Execution input output) := by
  unfold opt.rewrite.cleanup at run
  obtain ⟨firstPrune, pruneFirst, rest⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨merges, merged⟩, merge, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨secondPrune, pruneSecond, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨firstSweep, sweepFirst, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨secondSweep, sweepSecond, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨⟨swaps, result⟩, schedule, saved⟩ := (bind_eq_ok _ _ _).mp rest
  cases Result.ok_injective saved
  exact ⟨⟨firstPrune, merged, secondPrune, firstSweep, secondSweep, merges, swaps,
    pruneFirst, merge, pruneSecond, sweepFirst, sweepSecond, schedule⟩⟩

/-- The final scheduler has no candidate in these instruction rows. This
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

structure PruneChecks (p : ssa.SsaProgram) (f : ssa.SsaFunction) : Prop where
  verified : ssa.verify.verify_code f = ok 0#u8
  ids : FunctionIds p
  noClosureCreation : ∀ row ∈ f.blocks.val, TcoConcrete.blockMakeFuns row = []

structure MergeChecks (p : ssa.SsaProgram) (f : ssa.SsaFunction) (source : Program) : Prop where
  verified : ssa.verify.verify_code f = ok 0#u8
  instructionsFit : instructionCount f.blocks.val < 2 ^ 32
  segmentsFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32
  ids : FunctionIds p
  exported : ExportArity p source f

structure SweepChecks (p q : ssa.SsaProgram) (fi : Usize) (f : ssa.SsaFunction) (source : Program) : Prop where
  entry : ∃ block, f.blocks.val[0]? = some block
  input : ∀ run : DceExecution p q fi, Dce.StaticInput run source

/-- Static data for the programs encountered by the actual cleanup run.
An unchanged phase needs only the corresponding lowering equality. -/
structure StaticInput (p : ssa.SsaProgram) (fi : Usize) {f output : ssa.SsaFunction}
    (stages : Execution f output) (external : Exports) (source : Program) where
  prunedCode : Program
  mergedCode : Program
  prunedAgainCode : Program
  firstSweepCode : Program
  lastSweepCode : Program
  prunedLowered : CoreToFullSsa.program (replaceFunction p fi stages.firstPrune) external = some prunedCode
  mergedLowered : CoreToFullSsa.program (replaceFunction p fi stages.merged) external = some mergedCode
  prunedAgainLowered : CoreToFullSsa.program (replaceFunction p fi stages.secondPrune) external = some prunedAgainCode
  firstSweepLowered : CoreToFullSsa.program (replaceFunction p fi stages.firstSweep) external = some firstSweepCode
  lastSweepLowered : CoreToFullSsa.program (replaceFunction p fi stages.secondSweep) external = some lastSweepCode
  firstPrune : f ≠ stages.firstPrune → PruneChecks p f
  merge : stages.firstPrune ≠ stages.merged →
    MergeChecks (replaceFunction p fi stages.firstPrune) stages.firstPrune prunedCode
  secondPrune : stages.merged ≠ stages.secondPrune →
    PruneChecks (replaceFunction p fi stages.merged) stages.merged
  firstSweep : stages.secondPrune ≠ stages.firstSweep →
    SweepChecks (replaceFunction p fi stages.secondPrune) (replaceFunction p fi stages.firstSweep) fi
      stages.secondPrune prunedAgainCode
  secondSweep : stages.firstSweep ≠ stages.secondSweep →
    SweepChecks (replaceFunction p fi stages.firstSweep) (replaceFunction p fi stages.secondSweep) fi
      stages.firstSweep firstSweepCode
  noSchedule : NoSchedulableArithmetic stages.secondSweep

private theorem prune_stage {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f g : ssa.SsaFunction} {external : Exports}
    {source target : Program} (selected : p.functions.val[fi.val]? = some f)
    (run : opt.rewrite.remove_unreachable f = ok g)
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program (replaceFunction p fi g) external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : f ≠ g → PruneChecks p f) : ProductionOptStage contract source target := by
  by_cases same : f = g
  · subst g
    rw [replace_self selected, before] at after
    exact .ofIdentity contract (Option.some.inj after)
  · have domain := checked same
    refine .ofRemoveUnreachableVerified run selected rfl before after domain.verified domain.ids
      (outside _) ?_
    intro _ _ _ _ creator
    obtain ⟨row, member, found⟩ := List.mem_flatMap.mp creator
    rw [domain.noClosureCreation row member] at found
    cases found

private theorem merge_stage {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f g : ssa.SsaFunction} {count : U32} {external : Exports}
    {source target : Program} (selected : p.functions.val[fi.val]? = some f)
    (run : opt.rewrite.merge_blocks f = ok (count, g))
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program (replaceFunction p fi g) external = some target)
    (entries : ReferenceExternalEntries p external)
    (checked : f ≠ g → MergeChecks p f source) : ProductionOptStage contract source target := by
  by_cases same : f = g
  · subst g
    rw [replace_self selected, before] at after
    exact .ofIdentity contract (Option.some.inj after)
  · have domain := checked same
    exact .ofMergeBlocksVerified run selected rfl before after entries domain.verified domain.instructionsFit
      domain.segmentsFit domain.ids domain.exported

private theorem sweep_stage {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f g : ssa.SsaFunction} {external : Exports}
    {source target : Program} (selected : p.functions.val[fi.val]? = some f)
    (run : opt.rewrite.dce f = ok g)
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program (replaceFunction p fi g) external = some target)
    (entries : ReferenceExternalEntries p external)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : f ≠ g → SweepChecks p (replaceFunction p fi g) fi f source) :
    ProductionOptStage contract source target := by
  by_cases same : f = g
  · subst g
    rw [replace_self selected, before] at after
    exact .ofIdentity contract (Option.some.inj after)
  · have domain := checked same
    obtain ⟨_, entry⟩ := domain.entry
    obtain ⟨actual⟩ := dce_execution selected entry run
    obtain ⟨loweredTarget, lowered, stage⟩ := ProductionOptStage.ofDceVerified (contract := contract)
      actual before entries (domain.input actual)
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
extracted cleanup execution. The last scheduler is inert on the checked instruction domain. -/
theorem ProductionOptStage.ofCleanupExecution {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f output : ssa.SsaFunction}
    {external : Exports} {source target : Program}
    (phases : Cleanup.Execution f output)
    (selected : p.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program (replaceFunction p fi output) external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (data : Cleanup.StaticInput p fi phases external source) :
    ProductionOptStage contract source target := by
  have entries {core : ssa.SsaProgram} : ReferenceExternalEntries core external :=
    fun m n a pc found => (outside m n a pc found).elim
  have first : ProductionOptStage contract source data.prunedCode :=
    Cleanup.prune_stage selected phases.pruneFirst before data.prunedLowered outside data.firstPrune
  have second : ProductionOptStage contract data.prunedCode data.mergedCode :=
    Cleanup.merge_stage (Cleanup.replace_selected selected _) phases.merge data.prunedLowered
      (by rw [Cleanup.replace_twice]; exact data.mergedLowered) entries
      data.merge
  have third : ProductionOptStage contract data.mergedCode data.prunedAgainCode :=
    Cleanup.prune_stage (Cleanup.replace_selected selected _) phases.pruneSecond data.mergedLowered
      (by rw [Cleanup.replace_twice]; exact data.prunedAgainLowered) outside data.secondPrune
  have fourth : ProductionOptStage contract data.prunedAgainCode data.firstSweepCode :=
    Cleanup.sweep_stage (Cleanup.replace_selected selected _) phases.sweepFirst data.prunedAgainLowered
      (by rw [Cleanup.replace_twice]; exact data.firstSweepLowered) entries outside
      (by rw [Cleanup.replace_twice]; exact data.firstSweep)
  have fifth : ProductionOptStage contract data.firstSweepCode data.lastSweepCode :=
    Cleanup.sweep_stage (Cleanup.replace_selected selected _) phases.sweepSecond data.firstSweepLowered
      (by rw [Cleanup.replace_twice]; exact data.lastSweepLowered) entries outside
      (by rw [Cleanup.replace_twice]; exact data.secondSweep)
  have same := Cleanup.schedule_unchanged data.noSchedule phases.schedule
  rw [same, data.lastSweepLowered] at after
  cases Option.some.inj after
  exact ⟨fun runtime valid => (first.sound runtime valid).trans ((second.sound runtime valid).trans
    ((third.sound runtime valid).trans ((fourth.sound runtime valid).trans (fifth.sound runtime valid))))⟩

/-- Extract the cleanup phases from the supplied successful production run. -/
theorem ProductionOptStage.ofCleanupStatic {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {fi : Usize} {f output : ssa.SsaFunction}
    {external : Exports} {source target : Program}
    (run : opt.rewrite.cleanup f = ok output)
    (selected : p.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program (replaceFunction p fi output) external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : ∀ phases : Cleanup.Execution f output, Cleanup.StaticInput p fi phases external source) :
    ProductionOptStage contract source target := by
  obtain ⟨phases⟩ := Cleanup.execution run
  exact .ofCleanupExecution phases selected before after outside (checked phases)

end BeamcProofs.Opt.FullPassSound
