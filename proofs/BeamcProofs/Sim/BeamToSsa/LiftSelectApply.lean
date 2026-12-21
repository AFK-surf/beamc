import BeamcProofs.Sim.BeamToSsa.LiftSelectApplyDriver
import BeamcProofs.Sim.BeamToSsa.LiftSelectApplyVerify
import BeamcProofs.Sim.BeamToSsa.LiftSelectApplyPrepare
import BeamcProofs.Sim.BeamToSsa.LiftSelectApplyTarget
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.SelectApply

open Aeneas Aeneas.Std Result Spec FullMachine BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def index (isCaller : Bool) : Usize := if isCaller then 0#usize else 1#usize
private def pools : alloc.vec.Vec (alloc.vec.Vec ssa.LitNode) := vec [vec [], vec []]

private theorem planned (table : ssa.atoms.AtomTable) (names : table.names = ClosureCall.atoms) (isCaller : Bool) :
    lift_planned (planFromAtoms table) (index isCaller) = ok (.Ok (function isCaller, vec [])) := by
  let plan := planFromAtoms table
  let fid := (function isCaller).id
  have castIndex : UScalar.cast .Usize fid = index isCaller := by
    apply UScalar.eq_of_val_eq
    cases isCaller
    · change (UScalar.cast .Usize 1#u32).val = 1
      simp
    · change (UScalar.cast .Usize 0#u32).val = 0
      simp
  have castId : UScalar.cast .U32 (index isCaller) = fid := by
    apply UScalar.eq_of_val_eq
    cases isCaller
    · change (UScalar.cast .U32 1#usize).val = 1
      simp
    · change (UScalar.cast .U32 0#usize).val = 0
      simp
  have castModule : UScalar.cast .Usize (info isCaller).module = 0#usize := by
    apply UScalar.eq_of_val_eq
    cases isCaller
    all_goals change (UScalar.cast .Usize 0#u32).val = 0
    all_goals simp
  have castArity : UScalar.cast .U16 (info isCaller).arity = (function isCaller).arity := by
    cases isCaller <;> with_unfolding_all rfl
  have infoRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      plan.ctx.funcs (UScalar.cast .Usize fid) = ok (info isCaller) := by
    rw [castIndex]
    cases isCaller <;> with_unfolding_all rfl
  have moduleRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      plan.prog.modules (UScalar.cast .Usize (info isCaller).module) = ok beamModule := by
    rw [castModule]
    with_unfolding_all rfl
  have contextRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      plan.ctx.mods (UScalar.cast .Usize (info isCaller).module) = ok moduleContext := by
    rw [castModule]
    with_unfolding_all rfl
  have parameters : alloc.vec.from_elem_global ssa.ValType.Insts.CoreCloneClone .Term
      (UScalar.cast .Usize (info isCaller).arity) = ok (function isCaller).param_types := by
    rw [Evaluation.replicateValTypes]
    apply congrArg ok
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    cases isCaller
    all_goals simp [info, function, caller, TailCall.callee, echoFn, vec, alloc.vec.Vec.from_val]
  have inputEq : (⟨plan.ctx.atoms.names.deref, plan.ctx.extra, beamModule, moduleContext,
      plan.literals.deref⟩ : ssa.lift.LiftInput) = input := by
    change (⟨table.names.deref, TryCall.extraAtoms, beamModule, moduleContext,
      (vec []).deref⟩ : ssa.lift.LiftInput) = input
    rw [names]
    rfl
  have built := LiftFunction.lift_function_of_emission infoRun moduleRun contextRun
    (inputEq.symm ▸ prepared isCaller) (inputEq.symm ▸ emitted_ok isCaller) (compacted isCaller) parameters
    (by apply LiftFunction.ids_fit_of_lengths <;> cases isCaller <;>
      exact Nat.le_of_ble_eq_true (by with_unfolding_all rfl))
    (by apply LiftFunction.instructions_fit_of_small; cases isCaller <;>
      exact Nat.le_of_ble_eq_true (by with_unfolding_all rfl))
  rw [castArity] at built
  have liftFn : ssa.lift.lift_function plan.prog plan.ctx plan.literals.deref fid =
      ok (.Ok (function isCaller, vec [])) := by
    cases isCaller <;> exact built
  change lift_planned plan (index isCaller) = _
  simp only [lift_planned, lift, bind_ok, castId, liftFn, core.result.Result.Insts.CoreOpsTry.branch]
  change Aeneas.Std.bind (ssa.verify.verify_function (function isCaller)) _ = _
  simp only [verified, bind_ok]

private theorem finished (table : ssa.atoms.AtomTable) (names : table.names = ClosureCall.atoms) :
    lift_finish (planFromAtoms table) functions pools = ok (.Ok compiledProgram) := by
  have assembled : lift_finish (planFromAtoms table) functions pools =
      ok (.Ok { compiledProgram with atom_table := ClosureCall.atoms }) := by
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  rw [assembled]
  rfl

theorem compiles (table : ssa.atoms.AtomTable) (ready : lift_prepare beamProgram = ok (.Ok (planFromAtoms table)))
    (names : table.names = ClosureCall.atoms) : lift_program beamProgram = ok (.Ok compiledProgram) := by
  refine LiftParallel.sequential_at_prepared_base ready (finished table names) ?_ ?_
  · intro i inside
    change i < 2 at inside
    have row : i = 0 ∨ i = 1 := by omega
    rcases row with rfl | rfl <;> simp [LiftAssembly.poolPrefix, pools, vec]
  · intro i f localLits row pool
    have inside := (List.getElem?_eq_some_iff.mp row).1
    change i.val < 2 at inside
    have selected : i.val = 0 ∨ i.val = 1 := by omega
    rcases selected with selected | selected
    · obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (by simpa using selected)
      obtain rfl := Option.some.inj row.symm
      obtain rfl := Option.some.inj pool.symm
      exact planned table names true
    · obtain rfl : i = 1#usize := UScalar.eq_of_val_eq (by simpa using selected)
      obtain rfl := Option.some.inj row.symm
      obtain rfl := Option.some.inj pool.symm
      exact planned table names false

def outcome (value : Int) : Trace × Option (Final ⊕ State Unit) :=
  dispatch value (returned (.int 11)) (returned (.int 22)) (returned (.tuple [.int value]) (applyTrace value))

private theorem matching_returns (table : ssa.atoms.AtomTable) (value : Int) :
    TracedStep.run (sourceStep table) (dispatch value 5 5 10) (initial 2 value) = outcome value ∧
    TracedStep.run targetStep (dispatch value 5 5 9) (initial 0 value) = outcome value := by
  by_cases first : value = 1
  · subst value
    exact ⟨source_first table, target_first⟩
  by_cases second : value = 2
  · subst value
    exact ⟨source_second table, target_second⟩
  simpa only [outcome, dispatch, first, second, ite_false] using
    And.intro (source_returns table value first second) (target_returns value first second)

/-- The extracted compiler retains both integer cases and the default edge.
On the default edge, the projected call reads both MFA atoms at runtime,
resolves the export, and returns through the saved caller continuation. -/
theorem production_select_apply :
    ∃ table,
      lift_prepare beamProgram = ok (.Ok (planFromAtoms table)) ∧
      lift_program beamProgram = ok (.Ok compiledProgram) ∧
      LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals = some (decoded table) ∧
      LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external = some target ∧
      (sourceTables table).exports 31 32 3 = .function 2 ∧
      (sourceTables table).exports 31 33 1 = .function 18 ∧
      target.tables.exports 31 32 3 = .function 0 ∧
      target.tables.exports 31 33 1 = .function 10 ∧
      (decoded table).1.fetch ⟨31, 3⟩ = some (.select sourceSelect) ∧
      target.fetch ⟨31, 2⟩ = some targetSelect ∧
      (decoded table).1.fetch ⟨31, 12⟩ = some (.reference sourceApply) ∧
      target.fetch ⟨31, 7⟩ = some (.reference (.control targetApply)) ∧
      ∀ value : Int,
        TracedStep.run (sourceStep table) 2 (initial 2 value) =
          ([], some (.inr ((initial 2 value).atPc (dispatch value 4 7 10)))) ∧
        TracedStep.run targetStep 3 (initial 0 value) = ([], some (.inr (targetRouted value))) ∧
        TracedStep.run (sourceStep table) (dispatch value 5 5 10) (initial 2 value) = outcome value ∧
        TracedStep.run targetStep (dispatch value 5 5 9) (initial 0 value) = outcome value ∧
        (value ≠ 1 → value ≠ 2 →
          Entered (sourceStep table) 5 2 18 13 value ∧ Entered targetStep 4 0 10 8 value) := by
  obtain ⟨table, ready, names⟩ := prepare
  obtain ⟨sourceSelectSite, sourceApplySite⟩ := source_sites table
  obtain ⟨targetSelectSite, targetApplySite⟩ := target_sites
  refine ⟨table, ready, compiles table ready names, source_projected table, target_projected,
    source_entry table, source_export table, target_exports.1, target_exports.2,
    sourceSelectSite, targetSelectSite, sourceApplySite, targetApplySite, ?_⟩
  intro value
  obtain ⟨sourceDone, targetDone⟩ := matching_returns table value
  exact ⟨source_route table value 0, target_route value 0, sourceDone, targetDone,
    fun first second => ⟨source_enters table value first second, target_enters value first second⟩⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.SelectApply
