import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms32

/-! The finished atom table of every example built from `fixture`'s atom and
literal tables, 32-bit: numbering the representatives and listing the names
in sorted order. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program
open LiftOptimizedEcho.Fixture
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Each appearance's atom number, and the distinct names. -/
noncomputable def named32 (bits : System.Platform.numBits = 32) :
    Σ' r, ssa.atoms.AtomCollector.finish_loop2 (collected32 bits).1.2.appearances
      (alloc.vec.Vec.len (collected32 bits).1.2.appearances) 0#usize (marks32 bits).1 (reps32 bits).1
      (alloc.vec.Vec.new String) = ok r :=
  ⟨_, by conv_lhs => cbv⟩

/-- The atom numbers in name order. -/
noncomputable def ranked32 (bits : System.Platform.numBits = 32) :
    Σ' r, ssa.atoms.AtomCollector.finish_loop3 (alloc.vec.Vec.len (collected32 bits).1.2.appearances)
      { slice := (passDone32 bits).1 } (marks32 bits).1 0#usize (named32 bits).1.1
      (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len (named32 bits).1.2)) = ok r :=
  ⟨_, by conv_lhs => cbv⟩

/-- The finished atom table. -/
theorem table32 (bits : System.Platform.numBits = 32) :
    ssa.atoms.AtomCollector.finish (collected32 bits).1.2 =
      ok { names := (named32 bits).1.2, sorted := (ranked32 bits).1, appearance_ids := (named32 bits).1.1 } := by
  unfold ssa.atoms.AtomCollector.finish
  dsimp only
  simp only [(ordered32 bits).2, bind_ok, lift, alloc.vec.Vec.deref_mut]
  show (do let s2 ← ssa.atoms.sort_by_name (index32 bits) (names32 bits); _) = _
  have pair : ssa.atoms.AtomCollector.finish_loop2 (collected32 bits).1.2.appearances
      (alloc.vec.Vec.len (collected32 bits).1.2.appearances) 0#usize (marks32 bits).1 (reps32 bits).1
      (alloc.vec.Vec.new String) = ok ((named32 bits).1.1, (named32 bits).1.2) := (named32 bits).2
  simp only [sorted32 bits, (reps32 bits).2, (marks32 bits).2, pair, bind_ok, bind_tc_ok]
  show (do let sorted1 ← (ssa.atoms.AtomCollector.finish_loop3
      (alloc.vec.Vec.len (collected32 bits).1.2.appearances) { slice := (passDone32 bits).1 } (marks32 bits).1
      0#usize (named32 bits).1.1 (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len (named32 bits).1.2))); _) = _
  simp only [(ranked32 bits).2, bind_tc_ok]

/-- Seeding from a fresh collector. -/
theorem seed32 (bits : System.Platform.numBits = 32) :
    ∃ c0, ssa.atoms.AtomCollector.new = ok c0 ∧ seed_atom_names c0 = ok (seeded32 bits).1 := by
  have run := (seeded32 bits).2
  simp only [ssa.atoms.AtomCollector.new, bind_ok] at run
  exact ⟨_, rfl, run⟩

/-- Collection succeeds. -/
noncomputable def collectedOk32 (bits : System.Platform.numBits = 32) :
    Σ' v, (collected32 bits).1.1 = .Ok v := ⟨_, rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms
