import BeamcProofs.Sim.BeamToSsa.LiftClosureFixture

/-! A single exported caller performs `PUT_MAP_EXACT` under `TRY`. The
ordinary path returns the updated map. The handler returns the exception
class and reason it acquired from `TRY_CASE`. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapExact

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.program

private def putMap : beam.BeamInstr :=
  ⟨155#u16, vec [.Label 0#u32, .XReg 0#u32, .XReg 0#u32, .Unsigned 2#u64,
    .List (vec [.LiteralInt 10#i64, .XReg 1#u32])]⟩
private def deallocate : beam.BeamInstr := ⟨18#u16, vec [.Unsigned 1#u64]⟩
private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩

def beamModule : beam.BeamModule :=
  { TailCall.beamModule with
    exports := vec [⟨1#u32, 2#u32, 2#u32⟩]
    code := vec [TailCall.label 1#u64, ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 2#u64]⟩,
      TailCall.label 2#u64, ⟨12#u16, vec [.Unsigned 1#u64, .Unsigned 2#u64]⟩,
      ⟨104#u16, vec [.YReg 0#u32, .Label 3#u32]⟩, putMap, ⟨105#u16, vec [.YReg 0#u32]⟩,
      deallocate, ret, TailCall.label 3#u64, ⟨106#u16, vec [.YReg 0#u32]⟩,
      ⟨164#u16, vec [.XReg 0#u32, .List (vec [.XReg 0#u32, .XReg 1#u32])]⟩, deallocate, ret, ⟨3#u16, vec []⟩]
    max_opcode := 164#u32
    label_count := 4#u32
    function_count := 1#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def info : ssa.program.FuncInfo := ⟨0#u32, 0#usize, 1#usize, 14#usize, 32#u32, 2#u32⟩

def moduleContext : ssa.program.ModCtx :=
  let none := ssa.program.NONE
  { TailCall.plannedContext with label_func := vec [none, none, 0#u32, none] }

def planFromAtoms (table : ssa.atoms.AtomTable) : LiftPlan :=
  { TailCall.planFromAtoms table with
    prog := beamProgram
    ctx := ⟨table, TryCall.extraAtoms, vec [info], vec [moduleContext]⟩
    exports_in_order := vec [(2130303787010#u64, 0#u32)]
    fun_keys := vec [(2130303787010#u64, 0#u32)] }

def input : ssa.lift.LiftInput :=
  ⟨ClosureCall.atoms.deref, TryCall.extraAtoms, beamModule, moduleContext, (vec []).deref⟩

def entry : ssa.SsaBlock :=
  ⟨0#u32, vec [0#u32, 1#u32], vec [.RedsCheck 1#u32], .Jump 1#u32 (vec [0#u32, 1#u32])⟩

def updateMap (fail : U32) : ssa.SsaBlock :=
  ⟨1#u32, vec [2#u32, 3#u32], vec [.ConstSmall 5#u32 10#i64,
    .Prim (vec [6#u32]) .MapPutExact (vec [2#u32, 5#u32, 3#u32]) (some fail)], .Return (vec [6#u32])⟩

def handleError : ssa.SsaBlock :=
  ⟨2#u32, vec [], vec [.Prim (vec [7#u32, 8#u32, 9#u32]) .GetException (vec []) none,
    .MakeTuple 10#u32 (vec [7#u32, 8#u32]) false], .Return (vec [10#u32])⟩

def failureEdge : ssa.SsaBlock := ⟨3#u32, vec [], vec [], .Jump 2#u32 (vec [])⟩

def function : ssa.SsaFunction :=
  { echoFn with
    arity := 2#u16
    param_types := vec [.Term, .Term]
    blocks := vec [entry, updateMap 3#u32, handleError, failureEdge]
    val_types := vec (List.replicate 11 .Term) }

def compiledProgram : ssa.SsaProgram :=
  { echoCore ClosureCall.atoms with
    functions := vec [function]
    exports := vec [(31#u32, 32#u32, 2#u32, 0#u32)] }

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapExact
