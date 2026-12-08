import BeamcProofs.Sim.BeamToSsa.LiftTryCallFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TailCall

open Aeneas Aeneas.Std
open BeamcCore.Lift BeamcCore.Opt beamc_core BeamcCore.Lift.ssa.program
open scoped LiftOptimizedEcho.Fixture.Evaluation

def plannedContext : ssa.program.ModCtx :=
  let none := ssa.program.NONE
  ⟨31#u32, vec [31#u32, 32#u32, 33#u32, 34#u32], vec [],
    vec [none, none, 0#u32, none, 1#u32], vec []⟩

def functionInfo (isCaller : Bool) : ssa.program.FuncInfo :=
  if isCaller then ⟨0#u32, 0#usize, 1#usize, 4#usize, 32#u32, 1#u32⟩
  else ⟨0#u32, 4#usize, 5#usize, 8#usize, 33#u32, 1#u32⟩

def planFromAtoms (table : ssa.atoms.AtomTable) : LiftPlan :=
  { prog := beamProgram
    ctx := ⟨table, TryCall.plan.ctx.extra, vec [functionInfo true, functionInfo false], vec [plannedContext]⟩
    literals := vec []
    exports_in_order := TryCall.plan.exports_in_order
    fun_keys := TryCall.plan.fun_keys
    records := vec [] }

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TailCall
