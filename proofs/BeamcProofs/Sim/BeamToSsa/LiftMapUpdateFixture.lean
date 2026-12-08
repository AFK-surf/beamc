import BeamcProofs.Sim.BeamToSsa.LiftClosureFixture

/-! An exported caller replaces key 10 and inserts key 20. It then looks up
both keys and an untouched key 30. The failure continuation can still read
the original map and the updated map. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapUpdate

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.program

private def putMap : beam.BeamInstr :=
  ⟨154#u16, vec [.Label 0#u32, .XReg 0#u32, .XReg 3#u32, .Unsigned 3#u64,
    .List (vec [.LiteralInt 10#i64, .XReg 1#u32, .LiteralInt 20#i64, .XReg 2#u32])]⟩

private def getMap : beam.BeamInstr :=
  ⟨158#u16, vec [.Label 3#u32, .XReg 3#u32,
    .List (vec [.LiteralInt 10#i64, .XReg 0#u32, .LiteralInt 20#i64, .XReg 1#u32,
      .LiteralInt 30#i64, .XReg 2#u32])]⟩

private def tupleOf (items : alloc.vec.Vec beam.BeamArg) : beam.BeamInstr :=
  ⟨164#u16, vec [.XReg 0#u32, .List items]⟩

private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩

def beamModule : beam.BeamModule :=
  { TailCall.beamModule with
    exports := vec [⟨1#u32, 3#u32, 2#u32⟩]
    code := vec [TailCall.label 1#u64, ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 3#u64]⟩,
      TailCall.label 2#u64, putMap, getMap, tupleOf (vec [.XReg 0#u32, .XReg 1#u32, .XReg 2#u32, .XReg 3#u32]), ret,
      TailCall.label 3#u64, tupleOf (vec [.XReg 0#u32, .XReg 3#u32]), ret, ⟨3#u16, vec []⟩]
    max_opcode := 164#u32
    label_count := 4#u32
    function_count := 1#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def info : ssa.program.FuncInfo := ⟨0#u32, 0#usize, 1#usize, 10#usize, 32#u32, 3#u32⟩

def moduleContext : ssa.program.ModCtx :=
  let none := ssa.program.NONE
  { TailCall.plannedContext with label_func := vec [none, none, 0#u32, none] }

def planFromAtoms (table : ssa.atoms.AtomTable) : LiftPlan :=
  { TailCall.planFromAtoms table with
    prog := beamProgram
    ctx := ⟨table, TryCall.extraAtoms, vec [info], vec [moduleContext]⟩
    exports_in_order := vec [(2130303787011#u64, 0#u32)]
    fun_keys := vec [(2130303787011#u64, 0#u32)] }

def input : ssa.lift.LiftInput :=
  ⟨ClosureCall.atoms.deref, TryCall.extraAtoms, beamModule, moduleContext, (vec []).deref⟩

def entry : ssa.SsaBlock :=
  ⟨0#u32, vec [0#u32, 1#u32, 2#u32], vec [.RedsCheck 1#u32], .Jump 1#u32 (vec [0#u32, 1#u32, 2#u32])⟩

def updateAndRead (fail : U32) : ssa.SsaBlock :=
  ⟨1#u32, vec [3#u32, 4#u32, 5#u32], vec [
    .ConstSmall 9#u32 10#i64, .ConstSmall 10#u32 20#i64,
    .Prim (vec [11#u32]) .MapPutAssoc (vec [3#u32, 9#u32, 4#u32, 10#u32, 5#u32]) none,
    .ConstSmall 12#u32 10#i64, .ConstSmall 14#u32 20#i64, .ConstSmall 16#u32 30#i64,
    .Prim (vec [13#u32, 15#u32, 17#u32]) .MapGetElements (vec [11#u32, 12#u32, 14#u32, 16#u32]) (some fail),
    .MakeTuple 18#u32 (vec [13#u32, 15#u32, 17#u32, 11#u32]) false], .Return (vec [18#u32])⟩

def missing : ssa.SsaBlock :=
  ⟨2#u32, vec [6#u32, 7#u32], vec [.MakeTuple 19#u32 (vec [6#u32, 7#u32]) false], .Return (vec [19#u32])⟩

def failureEdge : ssa.SsaBlock := ⟨3#u32, vec [], vec [], .Jump 2#u32 (vec [3#u32, 11#u32])⟩

def function : ssa.SsaFunction :=
  { echoFn with
    arity := 3#u16
    param_types := vec [.Term, .Term, .Term]
    blocks := vec [entry, updateAndRead 3#u32, missing, failureEdge]
    val_types := vec (List.replicate 20 .Term) }

def compiledProgram : ssa.SsaProgram :=
  { echoCore ClosureCall.atoms with
    functions := vec [function]
    exports := vec [(31#u32, 32#u32, 3#u32, 0#u32)] }

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapUpdate
