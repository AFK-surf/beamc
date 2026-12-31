import BeamcProofs.Sim.BeamToSsa.LiftNonTailListDriver
import BeamcProofs.Sim.BeamToSsa.LiftNonTailListPrepare
import BeamcProofs.Sim.BeamToSsa.LiftNonTailListTarget
import BeamcProofs.Sim.BeamToSsa.LiftNonTailListVerify
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.NonTailList

open Aeneas Aeneas.Std Result Spec FullMachine BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private theorem planned (table : ssa.atoms.AtomTable) (names : table.names = ClosureCall.atoms) :
    lift_planned (planFromAtoms table) 0#usize = ok (.Ok (function, vec [])) := by
  let plan := planFromAtoms table
  have castZero : UScalar.cast .Usize (0#u32) = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp
  have castId : UScalar.cast .U32 (0#usize) = 0#u32 := by
    apply UScalar.eq_of_val_eq
    simp
  have castArity : UScalar.cast .U16 info.arity = 1#u16 := by
    apply UScalar.eq_of_val_eq
    simp [info]
  have infoRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      plan.ctx.funcs (UScalar.cast .Usize (0#u32)) = ok info := by
    rw [castZero]
    with_unfolding_all rfl
  have moduleRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      plan.prog.modules (UScalar.cast .Usize info.module) = ok beamModule := by
    change alloc.vec.Vec.index _ _ (UScalar.cast .Usize (0#u32)) = _
    rw [castZero]
    with_unfolding_all rfl
  have contextRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      plan.ctx.mods (UScalar.cast .Usize info.module) = ok moduleContext := by
    change alloc.vec.Vec.index _ _ (UScalar.cast .Usize (0#u32)) = _
    rw [castZero]
    with_unfolding_all rfl
  have parameters : alloc.vec.from_elem_global ssa.ValType.Insts.CoreCloneClone .Term
      (UScalar.cast .Usize info.arity) = ok (vec [.Term]) := by
    rw [Evaluation.replicateValTypes]
    apply congrArg ok
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    simp [info, vec, alloc.vec.Vec.from_val]
  have inputEq : (⟨plan.ctx.atoms.names.deref, plan.ctx.extra, beamModule, moduleContext,
      plan.literals.deref⟩ : ssa.lift.LiftInput) = input := by
    change (⟨table.names.deref, TryCall.extraAtoms, beamModule, moduleContext, (vec []).deref⟩ :
      ssa.lift.LiftInput) = input
    rw [names]
    rfl
  have built := LiftFunction.lift_function_of_emission infoRun moduleRun contextRun
    (inputEq.symm ▸ prepared) (inputEq.symm ▸ emitted_ok) compacted parameters
  rw [castArity] at built
  have liftFn : ssa.lift.lift_function plan.prog plan.ctx plan.literals.deref 0#u32 =
      ok (.Ok (function, vec [])) := built
  change lift_planned plan 0#usize = _
  simp only [lift_planned, lift, bind_ok, castId, liftFn, core.result.Result.Insts.CoreOpsTry.branch]
  change Aeneas.Std.bind (ssa.verify.verify_function function) _ = _
  simp only [verified, bind_ok]

private theorem finished (table : ssa.atoms.AtomTable) (names : table.names = ClosureCall.atoms) :
    lift_finish (planFromAtoms table) (vec [function]) (vec [vec []]) = ok (.Ok compiledProgram) := by
  have result : lift_finish (planFromAtoms table) (vec [function]) (vec [vec []]) =
      ok (.Ok { compiledProgram with atom_table := ClosureCall.atoms }) := by
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  rw [result]
  rfl

theorem compiles (table : ssa.atoms.AtomTable) (preparedPlan : lift_prepare beamProgram = ok (.Ok (planFromAtoms table)))
    (names : table.names = ClosureCall.atoms) : lift_program beamProgram = ok (.Ok compiledProgram) := by
  refine LiftParallel.sequential_at_prepared_base preparedPlan (finished table names) ?_ ?_
  · intro i inside
    change i < 1 at inside
    obtain rfl : i = 0 := by omega
    simp [LiftAssembly.poolPrefix]
  · intro i f localLits row pool
    have inside := (List.getElem?_eq_some_iff.mp row).1
    change i.val < 1 at inside
    have index : i.val = 0 := by omega
    obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (by simpa using index)
    obtain rfl := Option.some.inj row.symm
    obtain rfl := Option.some.inj pool.symm
    exact planned table names

/-- Two recursive calls saved each caller's Y0 (source) or the matching
SSA value slot. Each continuation records its exact resume PC and result slot. -/
def EnteredBoth (table : ssa.atoms.AtomTable) (outer inner tail : FullVal) : Prop :=
  TracedStep.run (sourceStep table) 10 (initial 2 10 (inputValue outer inner tail)) =
    ([], some (.inr (sourceEntered outer inner tail))) ∧
  savedRows (sourceEntered outer inner tail) 1024 =
    [(⟨31, 7⟩, some inner, 0, none), (⟨31, 7⟩, some outer, 0, none)] ∧
  TracedStep.run targetStep 14 (initial 0 10 (inputValue outer inner tail)) =
    ([], some (.inr (targetEntered outer inner tail))) ∧
  savedRows (targetEntered outer inner tail) 7 =
    [(⟨31, 12⟩, some inner, 0, some [9]), (⟨31, 12⟩, some outer, 0, some [9])]

def ReturnsBoth (table : ssa.atoms.AtomTable) (outer inner : FullVal) : Prop :=
  TracedStep.run (sourceStep table) 15 (initial 2 10 (inputValue outer inner .nil)) =
    ([], some (.inr (sourceLeafReturn outer inner))) ∧
  resumed (sourceLeafReturn outer inner) 7 1024 0 inner .nil 1 ∧
  TracedStep.run (sourceStep table) 18 (initial 2 10 (inputValue outer inner .nil)) =
    ([], some (.inr (sourceInnerReturn outer inner))) ∧
  resumed (sourceInnerReturn outer inner) 7 1024 0 outer (innerResult inner) 0 ∧
  TracedStep.run targetStep 21 (initial 0 10 (inputValue outer inner .nil)) =
    ([], some (.inr (targetLeafReturn outer inner))) ∧
  resumed (targetLeafReturn outer inner) 12 7 9 inner .nil 1 ∧
  TracedStep.run targetStep 23 (initial 0 10 (inputValue outer inner .nil)) =
    ([], some (.inr (targetInnerReturn outer inner))) ∧
  resumed (targetInnerReturn outer inner) 12 7 9 outer (innerResult inner) 0 ∧
  TracedStep.run (sourceStep table) 21 (initial 2 10 (inputValue outer inner .nil)) = returned (answer outer inner) ∧
  TracedStep.run targetStep 25 (initial 0 10 (inputValue outer inner .nil)) = returned (answer outer inner)

def ExitsBoth (table : ssa.atoms.AtomTable) (outer inner : FullVal) (bad : Int) : Prop :=
  TracedStep.run (sourceStep table) 15 (initial 2 10 (inputValue outer inner (.int bad))) =
    ([], some (.inr (sourceFault outer inner bad))) ∧
  (sourceFault outer inner bad).frame.point = ⟨31, 14⟩ ∧
  (sourceFault outer inner bad).stack = (sourceEntered outer inner (.int bad)).stack ∧
  TracedStep.run targetStep 22 (initial 0 10 (inputValue outer inner (.int bad))) =
    ([], some (.inr (targetFault outer inner bad))) ∧
  (targetFault outer inner bad).frame.point = ⟨31, 8⟩ ∧
  (targetFault outer inner bad).stack = (targetEntered outer inner (.int bad)).stack ∧
  TracedStep.run (sourceStep table) 16 (initial 2 10 (inputValue outer inner (.int bad))) = exited (.int bad) ∧
  TracedStep.run targetStep 23 (initial 0 10 (inputValue outer inner (.int bad))) = exited (.int bad)

/-- Real BEAM allocate/call/deallocate and tuple instructions compile and
link. With two recursive frames, both executions restore each caller's
saved value on return or unwind the same BADMATCH exception through both. -/
theorem production_nontail_list_frames :
    ∃ table,
      lift_prepare beamProgram = ok (.Ok (planFromAtoms table)) ∧
      lift_program beamProgram = ok (.Ok compiledProgram) ∧
      LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals = some (decoded table) ∧
      LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external = some target ∧
      (decoded table).1.tables.exports 31 32 1 = .function 2 ∧
      target.tables.exports 31 32 1 = .function 0 ∧
      (decoded table).1.fetch ⟨31, 4⟩ = some sourceAllocate ∧
      (decoded table).1.fetch ⟨31, 5⟩ = some sourceSplit ∧
      (decoded table).1.fetch ⟨31, 6⟩ = some sourceCall ∧
      (decoded table).1.fetch ⟨31, 7⟩ = some sourceTuple ∧
      (decoded table).1.fetch ⟨31, 8⟩ = some sourceDeallocate ∧
      (decoded table).1.fetch ⟨31, 14⟩ = some sourceRaise ∧
      target.fetch ⟨31, 9⟩ = some targetHead ∧
      target.fetch ⟨31, 10⟩ = some targetTail ∧
      target.fetch ⟨31, 11⟩ = some targetCall ∧
      target.fetch ⟨31, 12⟩ = some targetTuple ∧
      target.fetch ⟨31, 8⟩ = some targetRaise ∧
      (∀ outer inner tail, EnteredBoth table outer inner tail) ∧
      (∀ outer inner, ReturnsBoth table outer inner) ∧
      (∀ outer inner bad, ExitsBoth table outer inner bad) := by
  obtain ⟨table, preparedPlan, names⟩ := prepare
  obtain ⟨srcAlloc, srcSplit, srcCall, srcTuple, srcDealloc, srcRaise⟩ := source_sites table
  obtain ⟨ssaHead, ssaTail, ssaCall, ssaTuple, ssaRaise⟩ := target_sites
  refine ⟨table, preparedPlan, compiles table preparedPlan names, source_projected table, target_projected,
    source_entry table, target_entry, srcAlloc, srcSplit, srcCall, srcTuple, srcDealloc, srcRaise,
    ssaHead, ssaTail, ssaCall, ssaTuple, ssaRaise, ?_, ?_, ?_⟩
  · intro outer inner tail
    exact ⟨source_calls table outer inner tail 0, rfl, target_calls outer inner tail 0, rfl⟩
  · intro outer inner
    obtain ⟨beamLeaf, beamInner, beamResult⟩ := source_returns table outer inner
    obtain ⟨ssaLeaf, ssaInner, ssaResult⟩ := target_returns outer inner
    exact ⟨beamLeaf, ⟨rfl, rfl, rfl, rfl⟩, beamInner, ⟨rfl, rfl, rfl, rfl⟩,
      ssaLeaf, ⟨rfl, rfl, rfl, rfl⟩, ssaInner, ⟨rfl, rfl, rfl, rfl⟩, beamResult, ssaResult⟩
  · intro outer inner bad
    obtain ⟨beamFault, beamExit⟩ := source_rejects table outer inner bad
    obtain ⟨ssaFault, ssaExit⟩ := target_rejects outer inner bad
    exact ⟨beamFault, rfl, rfl, ssaFault, rfl, rfl, beamExit, ssaExit⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.NonTailList
