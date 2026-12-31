import BeamcProofs.Sim.BeamToSsa.LiftTryCallFixture
import BeamcProofs.Sim.BeamToSsa.LiftEchoRows
import BeamcProofs.Sim.BeamToSsa.LiftFunction

/-! A bounded selective scan. An exhausted mailbox returns zero. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Receive

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.program
open scoped Evaluation

private def label (n : U64) : beam.BeamInstr := ⟨1#u16, vec [.Unsigned n]⟩
private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩

def beamModule : beam.BeamModule :=
  { fixture with
    exports := vec [⟨1#u32, 0#u32, 2#u32⟩]
    code := vec [
      label 1#u64, ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 0#u64]⟩,
      label 2#u64, ⟨23#u16, vec [.Label 4#u32, .XReg 0#u32]⟩,
      ⟨43#u16, vec [.Label 3#u32, .XReg 0#u32, .LiteralInt 7#i64]⟩,
      ⟨21#u16, vec []⟩, ret,
      label 3#u64, ⟨24#u16, vec [.Label 2#u32]⟩,
      label 4#u64, ⟨64#u16, vec [.LiteralInt 0#i64, .XReg 0#u32]⟩, ret,
      ⟨3#u16, vec []⟩]
    max_opcode := 64#u32
    label_count := 5#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def info : ssa.program.FuncInfo := ⟨0#u32, 0#usize, 1#usize, 12#usize, 32#u32, 0#u32⟩

def moduleContext : ssa.program.ModCtx :=
  let none := ssa.program.NONE
  ⟨31#u32, vec [31#u32, 32#u32, 33#u32], vec [], vec [none, none, 0#u32, none, none], vec []⟩

def atoms : alloc.vec.Vec String := vec echoAtoms (by change 34 ≤ Usize.max; scalar_tac)

def function : ssa.SsaFunction :=
  { echoFn with
    arity := 0#u16
    param_types := vec []
    blocks := vec [
      ⟨0#u32, vec [], vec [.RedsCheck 1#u32], .Jump 1#u32 (vec [])⟩,
      ⟨1#u32, vec [], vec [.RedsCheck 1#u32, .RecvPeek 1#u32 2#u32],
        .Branch 2#u32 4#u32 (vec []) 3#u32 (vec [])⟩,
      ⟨2#u32, vec [], vec [.Prim (vec []) .RecvNext (vec []) none], .Jump 1#u32 (vec [])⟩,
      ⟨3#u32, vec [], vec [.ConstSmall 5#u32 0#i64], .Return (vec [5#u32])⟩,
      ⟨4#u32, vec [], vec [
        .ConstSmall 3#u32 7#i64, .Prim (vec [4#u32]) (.Cmp .EqExact) (vec [1#u32, 3#u32]) none],
        .Branch 4#u32 5#u32 (vec []) 2#u32 (vec [])⟩,
      ⟨5#u32, vec [], vec [.RecvRemove], .Return (vec [1#u32])⟩]
    val_types := vec [.Term, .Term, .Bool, .Term, .Bool, .Term] }

def compiledProgram : ssa.SsaProgram :=
  { echoCore atoms with
    functions := vec [function]
    exports := vec [(31#u32, 32#u32, 0#u32, 0#u32)] }

def input : ssa.lift.LiftInput :=
  ⟨atoms.deref, TryCall.extraAtoms, beamModule, moduleContext, (vec []).deref⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Receive
