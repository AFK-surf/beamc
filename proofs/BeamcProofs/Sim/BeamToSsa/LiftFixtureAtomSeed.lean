import BeamcProofs.Sim.BeamToSsa.LiftFixtureData

/-! The `lift_prepare` atom phases shared by every example built from
`fixture`'s atom and literal tables: seeding the well-known atoms and
collecting the module's. They read no code, so the examples that only
replace `fixture`'s code share these values (and the sort in
`LiftFixtureAtomSort*`). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Lift
open beamc_core
open LiftOptimizedEcho.Fixture
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- A program of `fixture` alone; its atom phases are every such example's. -/
def program : beam.BeamProgram := ⟨vec [fixture]⟩

noncomputable def seeded32 (bits : System.Platform.numBits = 32) :
    Σ' x, (do let col ← ssa.atoms.AtomCollector.new; ssa.program.seed_atom_names col) = ok x :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable def collected32 (bits : System.Platform.numBits = 32) :
    Σ' x, ssa.program.collect_input_modules program (seeded32 bits).1.2 = ok x :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable def ordered32 (bits : System.Platform.numBits = 32) :
    Σ' x, ssa.atoms.AtomCollector.finish_loop0 (alloc.vec.Vec.len (collected32 bits).1.2.appearances)
      (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len (collected32 bits).1.2.appearances)) 0#usize =
      ok x :=
  ⟨_, by conv_lhs => cbv⟩

/-- The sort's index slice and the names it sorts by. -/
noncomputable abbrev index32 (bits : System.Platform.numBits = 32) : Slice Std.U32 :=
  (ordered32 bits).1.slice

noncomputable abbrev names32 (bits : System.Platform.numBits = 32) : Slice String :=
  alloc.vec.Vec.deref (collected32 bits).1.2.appearances

noncomputable def buffer32 (bits : System.Platform.numBits = 32) :
    Σ' b, alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) (Slice.len (index32 bits)) 0#u32 =
      ok b :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable def seeded64 (bits : System.Platform.numBits = 64) :
    Σ' x, (do let col ← ssa.atoms.AtomCollector.new; ssa.program.seed_atom_names col) = ok x :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable def collected64 (bits : System.Platform.numBits = 64) :
    Σ' x, ssa.program.collect_input_modules program (seeded64 bits).1.2 = ok x :=
  ⟨_, by conv_lhs => cbv⟩

noncomputable def ordered64 (bits : System.Platform.numBits = 64) :
    Σ' x, ssa.atoms.AtomCollector.finish_loop0 (alloc.vec.Vec.len (collected64 bits).1.2.appearances)
      (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len (collected64 bits).1.2.appearances)) 0#usize =
      ok x :=
  ⟨_, by conv_lhs => cbv⟩

/-- The sort's index slice and the names it sorts by. -/
noncomputable abbrev index64 (bits : System.Platform.numBits = 64) : Slice Std.U32 :=
  (ordered64 bits).1.slice

noncomputable abbrev names64 (bits : System.Platform.numBits = 64) : Slice String :=
  alloc.vec.Vec.deref (collected64 bits).1.2.appearances

noncomputable def buffer64 (bits : System.Platform.numBits = 64) :
    Σ' b, alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) (Slice.len (index64 bits)) 0#u32 =
      ok b :=
  ⟨_, by conv_lhs => cbv⟩

end BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms
