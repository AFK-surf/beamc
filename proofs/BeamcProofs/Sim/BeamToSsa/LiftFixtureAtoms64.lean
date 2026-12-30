import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomSort64b

/-! The finished atom table of every example built from `fixture`'s atom and
literal tables, 64-bit: the sort assembled from its passes, then deduplicated
and numbered. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift
open beamc_core
open LiftOptimizedEcho.Fixture

/-- The atom table's merge sort, through its six passes. -/
theorem sorted64 (bits : System.Platform.numBits = 64) :
    ssa.atoms.sort_by_name (index64 bits) (names64 bits) = ok (passDone64 bits).1 := by
  unfold ssa.atoms.sort_by_name
  dsimp only
  simp only [(buffer64 bits).2, bind_ok]
  unfold ssa.atoms.sort_by_name_loop0
  rw [loop.eq_1]
  simp only [(pass64_1 bits).2, bind_ok]
  rw [loop.eq_1]
  simp only [(pass64_2 bits).2, bind_ok]
  rw [loop.eq_1]
  simp only [(pass64_3 bits).2, bind_ok]
  rw [loop.eq_1]
  simp only [(pass64_4 bits).2, bind_ok]
  rw [loop.eq_1]
  simp only [(pass64_5 bits).2, bind_ok]
  rw [loop.eq_1]
  simp only [(pass64_6 bits).2, bind_ok]
  rw [loop.eq_1]
  simp only [(passDone64 bits).2, bind_ok]

open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

noncomputable def reps64 (bits : System.Platform.numBits = 64) :
    Σ' r, alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
      (alloc.vec.Vec.len (collected64 bits).1.2.appearances) 0#u32 = ok r :=
  ⟨_, by conv_lhs => cbv⟩

/-- Each sorted appearance's representative: the first equal name. -/
noncomputable def marks64 (bits : System.Platform.numBits = 64) :
    Σ' r, ssa.atoms.AtomCollector.finish_loop1 (collected64 bits).1.2.appearances
      (alloc.vec.Vec.len (collected64 bits).1.2.appearances) { slice := (passDone64 bits).1 } (reps64 bits).1
      0#usize = ok r :=
  ⟨_, by conv_lhs => cbv⟩

end BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms
