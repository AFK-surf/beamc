import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms64

/-! The finished atom table of every example built from `fixture`'s atom and
literal tables, 64-bit: numbering the representatives and listing the names
in sorted order. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program
open LiftOptimizedEcho.Fixture
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Each appearance's atom number, and the distinct names. -/
noncomputable def named64 (bits : System.Platform.numBits = 64) :
    Σ' r, ssa.atoms.AtomCollector.finish_loop2 (collected64 bits).1.2.appearances
      (alloc.vec.Vec.len (collected64 bits).1.2.appearances) 0#usize (marks64 bits).1 (reps64 bits).1
      (alloc.vec.Vec.new String) = ok r :=
  ⟨_, by conv_lhs => cbv⟩

/-- The atom numbers in name order. -/
noncomputable def ranked64 (bits : System.Platform.numBits = 64) :
    Σ' r, ssa.atoms.AtomCollector.finish_loop3 (alloc.vec.Vec.len (collected64 bits).1.2.appearances)
      { slice := (passDone64 bits).1 } (marks64 bits).1 0#usize (named64 bits).1.1
      (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len (named64 bits).1.2)) = ok r :=
  ⟨_, by conv_lhs => cbv⟩

/-- The finished atom table. -/
theorem table64 (bits : System.Platform.numBits = 64) :
    ssa.atoms.AtomCollector.finish (collected64 bits).1.2 =
      ok { names := (named64 bits).1.2, sorted := (ranked64 bits).1, appearance_ids := (named64 bits).1.1 } := by
  unfold ssa.atoms.AtomCollector.finish
  dsimp only
  simp only [(ordered64 bits).2, bind_ok, lift, alloc.vec.Vec.deref_mut]
  show (do let s2 ← ssa.atoms.sort_by_name (index64 bits) (names64 bits); _) = _
  have pair : ssa.atoms.AtomCollector.finish_loop2 (collected64 bits).1.2.appearances
      (alloc.vec.Vec.len (collected64 bits).1.2.appearances) 0#usize (marks64 bits).1 (reps64 bits).1
      (alloc.vec.Vec.new String) = ok ((named64 bits).1.1, (named64 bits).1.2) := (named64 bits).2
  simp only [sorted64 bits, (reps64 bits).2, (marks64 bits).2, pair, bind_ok, bind_tc_ok]
  show (do let sorted1 ← (ssa.atoms.AtomCollector.finish_loop3
      (alloc.vec.Vec.len (collected64 bits).1.2.appearances) { slice := (passDone64 bits).1 } (marks64 bits).1
      0#usize (named64 bits).1.1 (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len (named64 bits).1.2))); _) = _
  simp only [(ranked64 bits).2, bind_tc_ok]

/-- Seeding from a fresh collector. -/
theorem seed64 (bits : System.Platform.numBits = 64) :
    ∃ c0, ssa.atoms.AtomCollector.new = ok c0 ∧ seed_atom_names c0 = ok (seeded64 bits).1 := by
  have run := (seeded64 bits).2
  simp only [ssa.atoms.AtomCollector.new, bind_ok] at run
  exact ⟨_, rfl, run⟩

/-- Collection succeeds. -/
noncomputable def collectedOk64 (bits : System.Platform.numBits = 64) :
    Σ' v, (collected64 bits).1.1 = .Ok v := ⟨_, rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms
