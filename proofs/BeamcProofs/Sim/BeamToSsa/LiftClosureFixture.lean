import BeamcProofs.Sim.BeamToSsa.LiftTailCallRows

/-! Two production BEAM functions. The exported caller captures its parameter
and calls the resulting zero-argument closure before constructing a tuple. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ClosureCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.program

def makeClosure : beam.BeamInstr :=
  ⟨171#u16, vec [.Unsigned 0#u64, .XReg 0#u32, .List (vec [.XReg 0#u32])]⟩

def invokeClosure : beam.BeamInstr := ⟨75#u16, vec [.Unsigned 0#u64]⟩

def makeTuple : beam.BeamInstr :=
  ⟨164#u16, vec [.XReg 0#u32, .List (vec [.XReg 0#u32, .LiteralInt 7#i64])]⟩

private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩

def beamModule : beam.BeamModule :=
  { TailCall.beamModule with
    funs := vec [⟨2#u32, 1#u32, 4#u32, 0#u32, 1#u32, 0#u32⟩]
    code := vec [TailCall.label 1#u64, TailCall.funcInfo 1#u32, TailCall.label 2#u64,
      makeClosure, invokeClosure, makeTuple, ret,
      TailCall.label 3#u64, TailCall.funcInfo 2#u32, TailCall.label 4#u64, ret, ⟨3#u16, vec []⟩]
    max_opcode := 171#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def info (isCaller : Bool) : ssa.program.FuncInfo :=
  if isCaller then ⟨0#u32, 0#usize, 1#usize, 7#usize, 32#u32, 1#u32⟩
  else ⟨0#u32, 7#usize, 8#usize, 11#usize, 33#u32, 1#u32⟩

def planFromAtoms (table : ssa.atoms.AtomTable) : LiftPlan :=
  { TailCall.planFromAtoms table with
    prog := beamProgram
    ctx := { (TailCall.planFromAtoms table).ctx with funcs := vec [info true, info false] } }

def atoms : alloc.vec.Vec String := vec TailCall.atoms (by change 35 ≤ Usize.max; scalar_tac)

def input : ssa.lift.LiftInput :=
  ⟨atoms.deref, TryCall.extraAtoms, beamModule, TailCall.plannedContext, (vec []).deref⟩

def callerBody : ssa.SsaBlock :=
  ⟨1#u32, vec [1#u32], vec [
    .MakeFun 3#u32 1#u32 (vec [1#u32]),
    .CallFun 4#u32 3#u32 (vec []) none,
    .ConstSmall 5#u32 7#i64,
    .MakeTuple 6#u32 (vec [4#u32, 5#u32]) false], .Return (vec [6#u32])⟩

def caller : ssa.SsaFunction :=
  { echoFn with
    blocks := vec [echoFn.blocks.val[0], callerBody]
    val_types := vec (List.replicate 7 .Term) }

def callee : ssa.SsaFunction := TailCall.callee

def function (isCaller : Bool) : ssa.SsaFunction := if isCaller then caller else callee

def functions : alloc.vec.Vec ssa.SsaFunction := vec [caller, callee]
def compiledProgram : ssa.SsaProgram := { echoCore atoms with functions }

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ClosureCall
