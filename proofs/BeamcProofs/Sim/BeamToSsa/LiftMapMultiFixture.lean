import BeamcProofs.Sim.BeamToSsa.LiftClosureFixture

/-! An exported function tests the input map, writes a dynamic binding, and
   reads two dynamic keys. The non-map branch exercises the production
   update failure and the missing-key branch keeps the original map. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapMulti

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.program

set_option Elab.async false
set_option maxHeartbeats 2000000

private def putMap (dest : U32) : beam.BeamInstr :=
  ⟨154#u16, vec [.Label 0#u32, .XReg 0#u32, .XReg dest, .Unsigned 4#u64,
    .List (vec [.XReg 1#u32, .XReg 2#u32])]⟩

private def getMap : beam.BeamInstr :=
  ⟨158#u16, vec [.Label 3#u32, .XReg 4#u32,
    .List (vec [.XReg 1#u32, .XReg 1#u32, .XReg 3#u32, .XReg 2#u32])]⟩

private def tupleOf (items : alloc.vec.Vec beam.BeamArg) : beam.BeamInstr :=
  ⟨164#u16, vec [.XReg 0#u32, .List items]⟩

private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩

def beamModule : beam.BeamModule :=
  { TailCall.beamModule with
    exports := vec [⟨1#u32, 4#u32, 2#u32⟩]
    code := vec [TailCall.label 1#u64, ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 4#u64]⟩,
      TailCall.label 2#u64, ⟨156#u16, vec [.Label 4#u32, .XReg 0#u32]⟩, putMap 4#u32, getMap,
      tupleOf (vec [.XReg 1#u32, .XReg 2#u32, .XReg 4#u32]), ret,
      TailCall.label 3#u64, tupleOf (vec [.XReg 0#u32, .XReg 4#u32]), ret,
      TailCall.label 4#u64, putMap 0#u32, ret, ⟨3#u16, vec []⟩]
    max_opcode := 164#u32
    label_count := 5#u32
    function_count := 1#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def info : ssa.program.FuncInfo := ⟨0#u32, 0#usize, 1#usize, 14#usize, 32#u32, 4#u32⟩

def moduleContext : ssa.program.ModCtx :=
  let none := ssa.program.NONE
  { TailCall.plannedContext with label_func := vec [none, none, 0#u32, none, none] }

def planFromAtoms (table : ssa.atoms.AtomTable) : LiftPlan :=
  { TailCall.planFromAtoms table with
    prog := beamProgram
    ctx := ⟨table, TryCall.extraAtoms, vec [info], vec [moduleContext]⟩
    exports_in_order := vec [(2130303787012#u64, 0#u32)]
    fun_keys := vec [(2130303787012#u64, 0#u32)] }

def input : ssa.lift.LiftInput :=
  ⟨ClosureCall.atoms.deref, TryCall.extraAtoms, beamModule, moduleContext, (vec []).deref⟩

def entry : ssa.SsaBlock :=
  ⟨0#u32, vec [0#u32, 1#u32, 2#u32, 3#u32], vec [.RedsCheck 1#u32],
    .Jump 1#u32 (vec [0#u32, 1#u32, 2#u32, 3#u32])⟩

def guard (yes no : U32) : ssa.SsaBlock :=
  ⟨1#u32, vec [4#u32, 5#u32, 6#u32, 7#u32],
    vec [.Prim (vec [14#u32]) (.TypeTest .Map) (vec [4#u32]) none],
    .Branch 14#u32 yes (vec []) no (vec [4#u32, 5#u32, 6#u32])⟩

def missing : ssa.SsaBlock :=
  ⟨2#u32, vec [8#u32, 9#u32], vec [.MakeTuple 19#u32 (vec [8#u32, 9#u32]) false], .Return (vec [19#u32])⟩

def nonMap : ssa.SsaBlock :=
  ⟨3#u32, vec [10#u32, 11#u32, 12#u32],
    vec [.Prim (vec [20#u32]) .MapPutAssoc (vec [10#u32, 11#u32, 12#u32]) none], .Return (vec [20#u32])⟩

def updateAndRead (fail : U32) : ssa.SsaBlock :=
  ⟨4#u32, vec [], vec [
    .Prim (vec [15#u32]) .MapPutAssoc (vec [4#u32, 5#u32, 6#u32]) none,
    .Prim (vec [16#u32, 17#u32]) .MapGetElements (vec [15#u32, 5#u32, 7#u32]) (some fail),
    .MakeTuple 18#u32 (vec [16#u32, 17#u32, 15#u32]) false], .Return (vec [18#u32])⟩

def failureEdge : ssa.SsaBlock := ⟨5#u32, vec [], vec [], .Jump 2#u32 (vec [4#u32, 15#u32])⟩

def function : ssa.SsaFunction :=
  { echoFn with
    arity := 4#u16
    param_types := vec (List.replicate 4 .Term)
    blocks := vec [entry, guard 4#u32 3#u32, missing, nonMap, updateAndRead 5#u32, failureEdge]
    val_types := vec (List.replicate 14 .Term ++ [.Bool] ++ List.replicate 6 .Term) }

def compiledProgram : ssa.SsaProgram :=
  { echoCore ClosureCall.atoms with
    functions := vec [function]
    exports := vec [(31#u32, 32#u32, 4#u32, 0#u32)] }

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapMulti
