import BeamcProofs.Sim.BeamToSsa.LiftMarkerReceiveDriver
import BeamcProofs.Sim.BeamToSsa.LiftMarkerReceivePrepare
import BeamcProofs.Sim.BeamToSsa.LiftMarkerReceiveSource
import BeamcProofs.Sim.BeamToSsa.LiftMarkerReceiveTarget
import BeamcProofs.Sim.BeamToSsa.LiftMarkerReceiveVerify
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive

open Aeneas Aeneas.Std Result Spec FullMachine BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private theorem compacted : ssa.verify.compact_and_mark_loops_core emitted.blocks =
    ok (.Ok function.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem planned (table : ssa.atoms.AtomTable) (names : table.names = atoms) :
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

private theorem finished (table : ssa.atoms.AtomTable) (names : table.names = atoms) :
    lift_finish (planFromAtoms table) (vec [function]) (vec [vec []]) = ok (.Ok compiledProgram) := by
  have result : lift_finish (planFromAtoms table) (vec [function]) (vec [vec []]) =
      ok (.Ok { compiledProgram with atom_table := atoms }) := by
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  rw [result]
  rfl

theorem compiles : lift_program beamProgram = ok (.Ok compiledProgram) := by
  obtain ⟨table, ready, names⟩ := prepare
  refine LiftParallel.sequential_at_prepared_base ready (finished table names) ?_ ?_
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

/-- The observation includes the selected message and the retained mailbox
before return, or the untouched marked mailbox and PC at suspension. -/
def Execution (step : Step) (entry waitPc : Nat) (input : FullVal) (scenario : Scenario) : Prop :=
  let start := initial entry input scenario
  match referenceOf input with
  | none => ∃ fuel, Returns step start fuel [.evRecv receiver (.int 7)] (.int 7) unmarkedRemoval
  | some _ =>
    match scenario with
    | .blocked => ∃ fuel, Suspends step start fuel waitPc
    | .timedOut => ∃ fuel, Returns step start fuel [.evYield] (.int 0) afterExpiry
    | .arrived first =>
      let selected := if first.exactEq (.int 7) then first else .int 7
      ∃ fuel, Returns step start fuel [.evYield, .evRecv receiver selected] selected (afterRemoval first)

/-- The extracted compiler links a marker-directed receive with distinct
resumption and timeout edges. Both linked machines select the first exact
match after the marker and preserve every unconsumed message. -/
theorem production_marker_receive_timeout :
    ∃ table,
      lift_prepare beamProgram = ok (.Ok (planFromAtoms table)) ∧
      table.names = atoms ∧
      lift_program beamProgram = ok (.Ok compiledProgram) ∧
      LiftSourceNames.projectModules linkage (planFromAtoms table) literals = some (decoded table) ∧
      LiftSsaExt.program (funIndex := none) compiledProgram Receive.external = some target ∧
      (decoded table).1.tables.exports 31 32 1 = .function 2 ∧
      target.tables.exports 31 32 1 = .function 0 ∧
      ∀ input scenario, Execution (sourceStep table) 2 16 input scenario ∧
        Execution targetStep 0 14 input scenario := by
  obtain ⟨table, prepared, names⟩ := prepare
  refine ⟨table, prepared, names, compiles, source_projected table, target_projected,
    source_entry table, target_entry, ?_⟩
  intro input scenario
  cases seen : referenceOf input with
  | none =>
    simp only [Execution, seen]
    exact ⟨⟨9, source_unmarked table input seen scenario⟩, ⟨14, target_unmarked input seen scenario⟩⟩
  | some ref =>
    have same : input = .ref ref := by
      cases input <;> simp [referenceOf] at seen
      exact congrArg FullVal.ref seen
    subst input
    simp only [Execution, reference_of_ref]
    cases scenario with
    | blocked => exact ⟨⟨8, source_blocked table ref⟩, ⟨12, target_blocked ref⟩⟩
    | timedOut => exact ⟨⟨10, source_expiry table ref⟩, ⟨14, target_expiry ref⟩⟩
    | arrived first =>
      cases passes : first.exactEq (.int 7)
      · simp only [passes, Bool.false_eq_true, ite_false]
        exact ⟨⟨19, source_arrived_skip table ref first passes⟩, ⟨28, target_arrived_skip ref first passes⟩⟩
      · simp only [passes, ite_true]
        exact ⟨⟨13, source_arrived_hit table ref first passes⟩, ⟨20, target_arrived_hit ref first passes⟩⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive
