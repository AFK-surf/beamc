import BeamcProofs.Sim.BeamToSsa.LiftFixtureData

/-! The extracted atom collector reads a module's atom and literal tables. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift beamc_core
open LiftOptimizedEcho.Fixture

set_option maxHeartbeats 3000000

open BeamcCore.Lift.ssa.program

private theorem collect_module_fields {left right : beam.BeamModule}
    (atoms : left.atoms = right.atoms) (literals : left.literals = right.literals)
    (col : ssa.atoms.AtomCollector) :
    collect_module left col = collect_module right col := by
  have body : collect_module_loop0.body left = collect_module_loop0.body right := by
    funext next index
    unfold collect_module_loop0.body
    rw [atoms, literals]
  unfold collect_module collect_module_loop0
  rw [body]

private theorem collect_singleton (m : beam.BeamModule) (col : ssa.atoms.AtomCollector) :
    collect_modules ⟨vec [m]⟩ col = (do
      let pos ← lift (UScalar.cast .U32 (alloc.vec.Vec.len col.appearances))
      let bases ← alloc.vec.Vec.push (vec []) pos
      let (result, next) ← collect_module m col
      match result with
      | .Ok literals => do
        let decoded ← alloc.vec.Vec.push (vec []) literals
        ok (.Ok (bases, decoded), next)
      | .Err error => ok (.Err error, next)) := by
  unfold collect_modules
  change collect_modules_loop (vec [m]) col 1#usize (vec []) (vec []) 0#usize = _
  conv_lhs => unfold collect_modules_loop; rw [loop.eq_1]
  have zero_ne_one : (0#usize : Usize) ≠ 1#usize := by decide
  have at_zero : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamModule)
      (vec [m]) 0#usize = ok m := by rfl
  have increment : (0#usize : Usize) + 1#usize = ok 1#usize := by
    obtain ⟨sum, added, value⟩ :=
      (BeamcProofs.Ssa.spec_iff_ok _ _).mp
        (UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have equal : sum = 1#usize := UScalar.eq_of_val_eq value
    simpa only [equal] using added
  simp only [collect_modules_loop.body, ite_eq_right zero_ne_one, at_zero, bind_ok, increment,
    Std.bind_assoc]
  congr 1
  funext pos
  congr 1
  funext bases
  congr 1
  funext pair
  obtain ⟨result, next⟩ := pair
  cases result with
  | Err error =>
    change Std.bind (ok _) _ = ok (core.result.Result.Err error, next)
    rw [bind_ok]
  | Ok literals =>
    change Std.bind (Std.bind ((vec []).push literals) _) _ = _
    rw [Std.bind_assoc]
    congr 1
    funext decoded
    rw [bind_ok]
    change loop _ (next, bases, decoded, 1#usize) = _
    rw [loop.eq_1]
    simp only [ite_true, bind_ok]

/-- Collecting a single module depends only on its atom and literal tables. -/
theorem collect_singleton_fields {left right : beam.BeamModule}
    (atoms : left.atoms = right.atoms) (literals : left.literals = right.literals)
    (col : ssa.atoms.AtomCollector) :
    collect_input_modules ⟨vec [left]⟩ col = collect_input_modules ⟨vec [right]⟩ col := by
  unfold collect_input_modules
  rw [collect_singleton, collect_singleton, collect_module_fields atoms literals col]

end BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms
