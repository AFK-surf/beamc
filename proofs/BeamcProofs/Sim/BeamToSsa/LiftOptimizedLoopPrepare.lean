import BeamcProofs.Sim.BeamToSsa.LiftFixtureFacts

/-! A hand-written loop for the jump and fall-through landings.

    0 label 1   1 func_info   2 label 2   3 jump L3
    4 label 3   5 label 4     6 jump L3   7 int_code_end

Block 1 jumps forward to block 2, the loop header; block 2 falls through to
block 3, which jumps back to block 2. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program
namespace Loop

def label (n : U64) : beam.BeamInstr := ⟨1#u16, vec [.Unsigned n]⟩
def jump (target : U32) : beam.BeamInstr := ⟨61#u16, vec [.Label target]⟩

def beamModule : beam.BeamModule :=
  { fixture with
    code := vec [label 1#u64, ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64]⟩,
      label 2#u64, jump 3#u32, label 3#u64, label 4#u64, jump 3#u32, ⟨3#u16, vec []⟩]
    max_opcode := 61#u32
    label_count := 5#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

/-- The compacted rows: the entry, the forward jump, the loop header with its
inserted reduction check, and the back jump. -/
def function : ssa.SsaFunction :=
  { echoFn with
    blocks := vec [⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], .Jump 1#u32 (vec [])⟩,
      ⟨1#u32, vec [], vec [], .Jump 2#u32 (vec [])⟩,
      ⟨2#u32, vec [], vec [.RedsCheck 1#u32], .Jump 3#u32 (vec [])⟩,
      ⟨3#u32, vec [], vec [], .Jump 2#u32 (vec [])⟩]
    val_types := vec [.Term, .Term] }

def core (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { echoCore atoms with functions := vec [function] }

def info : ssa.program.FuncInfo :=
  ⟨0#u32, 0#usize, 1#usize, 7#usize, 32#u32, 1#u32⟩

end Loop

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
