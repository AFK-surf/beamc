import BeamcProofs.Sim.BeamToSsa.LiftFixtureFacts

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program
open scoped Evaluation
open Evaluation (replicateValTypes)

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450

namespace Branch

def label (n : U64) : beam.BeamInstr := ⟨1#u16, vec [.Unsigned n]⟩
def ret : beam.BeamInstr := ⟨19#u16, vec []⟩
def move (value : I64) : beam.BeamInstr := ⟨64#u16, vec [.LiteralInt value, .XReg 0#u32]⟩

def bytecode : beam.BeamInstr :=
  ⟨59#u16, vec [.XReg 0#u32, .Label 4#u32, .List (vec [.LiteralInt 0#i64, .Label 3#u32]) ]⟩

def beamModule : beam.BeamModule :=
  { fixture with
    code := vec [label 1#u64, ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64]⟩,
      label 2#u64, bytecode, label 4#u64, move 9#i64, ret, label 3#u64, move 7#i64, ret,
      ⟨3#u16, vec []⟩]
    max_opcode := 64#u32
    label_count := 5#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def entryRow (branch : U32) : ssa.SsaBlock :=
  ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], .Jump branch (vec [0#u32])⟩

def switchRow (id hit fallback : U32) : ssa.SsaBlock :=
  ⟨id, vec [1#u32], vec [], .Switch 1#u32 .Exact (vec [⟨.Small 0#i64, hit, vec []⟩]) fallback (vec [])⟩

def returnRow (id result : U32) (value : I64) : ssa.SsaBlock :=
  ⟨id, vec [], vec [.ConstSmall result value], .Return (vec [result])⟩

def function : ssa.SsaFunction :=
  { echoFn with
    blocks := vec [entryRow 1#u32, switchRow 1#u32 3#u32 2#u32, returnRow 2#u32 3#u32 9#i64,
      returnRow 3#u32 4#u32 7#i64]
    val_types := vec [.Term, .Term, .Term, .Term, .Term] }

def core (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { echoCore atoms with functions := vec [function] }

def info : ssa.program.FuncInfo :=
  ⟨0#u32, 0#usize, 1#usize, 10#usize, 32#u32, 1#u32⟩

structure PreparedBranch where
  plan : LiftPlan
  context : ssa.program.ModCtx
  prepared : lift_prepare beamProgram = ok (.Ok plan)
  modules : plan.prog.modules.val = [beamModule]
  contexts : plan.ctx.mods.val = [context]
  functions : plan.ctx.funcs.val = [info]
  named : context.mod_atom.val = 31
  atoms : plan.ctx.atoms.names.val = echoAtoms
  literals : plan.literals.val = []

noncomputable def prepareBranch32 (bits : System.Platform.numBits = 32) : PreparedBranch := by
  exact ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, rfl, rfl, rfl⟩

noncomputable def prepareBranch64 (bits : System.Platform.numBits = 64) : PreparedBranch := by
  exact ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Branch

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
