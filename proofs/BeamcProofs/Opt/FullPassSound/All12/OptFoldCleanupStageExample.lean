import BeamcProofs.Opt.Extracted.CleanupStaticStage
import BeamcProofs.Opt.FullPassSound.All12.OptFoldCleanupRunExample

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 1000000

namespace BeamcProofs.Opt.FullPassSound.OptFoldExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn Dce FoldLiteralExample
open Pipeline (replaceFunction)
open scoped OptimizerFixture.Evaluation

theorem cleaned_writeback : replaceFunction output 0#usize cleanedFn = cleaned := rfl

theorem retained_writeback : replaceFunction output 0#usize afterFn = output :=
  Cleanup.replace_self rfl

private def rawWrite : PrimBlock := ⟨.move, [.constant (.i64 41)], [2], none⟩
private def taggedWrite : PrimBlock := ⟨.move, [.constant (.int 41)], [3], none⟩

private theorem all_constant {source : Program} {m pc : Nat} {body : PrimBlock}
    (lowered : CoreToFullSsa.program output external = some source)
    (stored : (source.blocks m)[pc]? = some (.prim body)) : ConstantWrite body := by
  have blocks : source.blocks m =
      (List.lookup m [(0, #[.prim rawWrite, .prim taggedWrite, .control (.retMany [.param 4])])]).getD #[] := by
    conv_lhs at lowered => cbv
    exact (congrArg (fun code : Program => code.blocks m) (Option.some.inj lowered)).symm
  rw [blocks] at stored
  by_cases moduleZero : m = 0
  · subst m
    rcases pc with _ | (_ | (_ | pc))
    · change some (Block.prim rawWrite) = some (.prim body) at stored
      cases stored
      exact ⟨.i64 41, 2, rfl⟩
    · change some (Block.prim taggedWrite) = some (.prim body) at stored
      cases stored
      exact ⟨.int 41, 3, rfl⟩
    · change some (Block.control (.retMany [.param 4])) = some (.prim body) at stored
      cases stored
    · change #[Block.prim rawWrite, .prim taggedWrite, .control (.retMany [.param 4])][pc + 3]? =
        some (.prim body) at stored
      simp at stored
  · have unequal : (m == 0) = false := by simp [moduleZero]
    simp [List.lookup, unequal] at stored

private theorem ids : FunctionIds output := by
  intro i f read
  change [afterFn][i]? = some f at read
  cases i with
  | zero =>
    have same : f = afterFn := Option.some.inj read.symm
    subst f
    rfl
  | succ i => simp at read

private theorem export_arity {source : Program}
    (lowered : CoreToFullSsa.program output external = some source) :
    ExportArity output source afterFn := by
  apply export_arity_of_table lowered ids (fi := 0#usize) rfl (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify after_verified)
  · intro m n a id named _ f atSlot
    have same : f = afterFn := Option.some.inj atSlot.symm
    subst f
    rw [CoreToFullSsa.programLink_exportId] at named
    obtain ⟨⟨rowMod, rowFun, rowArity, rowId⟩, member, located⟩ :=
      List.exists_of_findSome?_eq_some named
    change (rowMod, rowFun, rowArity, rowId) ∈ [(0#u32, 1#u32, 1#u32, 0#u32)] at member
    cases List.mem_singleton.mp member
    simp at located
    exact located.2.2.1
  · intro _ _ _ impossible
    cases impossible

private theorem edges_fit {graph} (built : ssa.verify.build_segments afterFn = ok graph) :
    graph.slist.val.length < 2 ^ 32 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs at built => cbv
    cases Result.ok_injective built
    change 0 < 2 ^ 32
    decide

private theorem dead_literal_checks {source : Program}
    (lowered : CoreToFullSsa.program output external = some source)
    (run : DceExecution output (replaceFunction output 0#usize cleanedFn) 0#usize) :
    Dce.StaticInput run source := by
  have original : afterFn = run.original := Option.some.inj run.sourceAt
  refine ⟨original ▸ (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify after_verified), ?_, ?_, ?_, fun _ _ _ _ atCode => all_constant lowered atCode,
    ?_, ids, original ▸ export_arity lowered⟩
  · rw [← original]
    change 2 < 2 ^ 32
    decide
  · rw [← original]
    change 1 ≤ 2 ^ 32
    decide
  · rw [cleaned_writeback]
    decide
  · rw [← original]
    exact fun _ => edges_fit

private theorem no_schedule : Cleanup.NoSchedulableArithmetic cleanedFn := by
  intro block member instruction present candidate
  have same : block = row (vector [folded]) := List.mem_singleton.mp member
  rw [same] at present
  have occurrence : instruction = folded := List.mem_singleton.mp present
  rw [occurrence]
  intro impossible
  change ok none = ok (some candidate) at impossible
  cases ok_injective impossible

noncomputable def cleanup_checks {source target : Program}
    (before : CoreToFullSsa.program output external = some source)
    (after : CoreToFullSsa.program cleaned external = some target)
    (phases : Cleanup.Execution afterFn cleanedFn) :
    Cleanup.StaticInput output 0#usize phases external source := by
  rcases phases with ⟨firstPrune, merged, secondPrune, firstSweep, secondSweep, merges, swaps,
    pruneFirst, merge, pruneSecond, sweepFirst, sweepSecond, schedule⟩
  have same := Result.ok_injective (pruneFirst.symm.trans prune_preserves_block)
  subst firstPrune
  have same : merged = afterFn :=
    congrArg Prod.snd (Result.ok_injective (merge.symm.trans merge_preserves_block))
  subst merged
  have same := Result.ok_injective (pruneSecond.symm.trans prune_preserves_block)
  subst secondPrune
  have same := Result.ok_injective (sweepFirst.symm.trans dce_removes_raw)
  subst firstSweep
  have same := Result.ok_injective (sweepSecond.symm.trans dce_keeps_result)
  subst secondSweep
  refine {
    facts := BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify after_verified
    rows := by unfold BeamcProofs.Opt.Preserve.RowsFit; decide
    prunedCode := source
    mergedCode := source
    prunedAgainCode := source
    firstSweepCode := target
    lastSweepCode := target
    prunedLowered := retained_writeback.symm ▸ before
    mergedLowered := retained_writeback.symm ▸ before
    prunedAgainLowered := retained_writeback.symm ▸ before
    firstSweepLowered := cleaned_writeback.symm ▸ after
    lastSweepLowered := cleaned_writeback.symm ▸ after
    firstPrune := fun different => (different rfl).elim
    merge := fun different => (different rfl).elim
    secondPrune := fun different => (different rfl).elim
    firstSweep := ?_
    secondSweep := fun different => (different rfl).elim
    noSchedule := no_schedule }
  rw [retained_writeback]
  exact fun _ => ⟨fun run =>
    let si := dead_literal_checks before run
    ⟨si.declarations, si.omitted, si.ids, si.exported⟩⟩

end BeamcProofs.Opt.FullPassSound.OptFoldExample
