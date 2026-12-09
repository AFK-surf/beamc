import BeamcProofs.Sim.BeamToSsa.LiftClosureFixture

/-! Read an eight-bit header, skip three padding bits, and extract the
remaining byte-aligned payload or an explicit byte count. The tail check
requires the requested slice to consume the packet. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryHeaderSlice

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.program

set_option Elab.async false
set_option maxHeartbeats 2000000

private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩

def beamModule : beam.BeamModule :=
  { TailCall.beamModule with
    exports := vec [⟨1#u32, 2#u32, 2#u32⟩]
    code := vec [TailCall.label 1#u64, ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 2#u64]⟩,
      TailCall.label 2#u64,
      ⟨166#u16, vec [.Label 3#u32, .XReg 0#u32, .Unsigned 2#u64, .XReg 2#u32]⟩,
      ⟨117#u16, vec [.Label 3#u32, .XReg 2#u32, .Unsigned 3#u64, .LiteralInt 8#i64,
        .Unsigned 1#u64, .Unsigned 0#u64, .XReg 3#u32]⟩,
      ⟨120#u16, vec [.Label 3#u32, .XReg 2#u32, .LiteralInt 3#i64, .Unsigned 1#u64, .Unsigned 0#u64]⟩,
      ⟨119#u16, vec [.Label 3#u32, .XReg 2#u32, .Unsigned 4#u64, .XReg 1#u32,
        .Unsigned 8#u64, .Unsigned 0#u64, .XReg 4#u32]⟩,
      ⟨121#u16, vec [.Label 3#u32, .XReg 2#u32, .Unsigned 0#u64]⟩,
      ⟨164#u16, vec [.XReg 0#u32, .List (vec [.XReg 3#u32, .XReg 4#u32])]⟩, ret,
      TailCall.label 3#u64, ⟨64#u16, vec [.LiteralInt (-1)#i64, .XReg 0#u32]⟩, ret, ⟨3#u16, vec []⟩]
    max_opcode := 166#u32
    label_count := 4#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def info : ssa.program.FuncInfo := ⟨0#u32, 0#usize, 1#usize, 13#usize, 32#u32, 2#u32⟩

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

def body (startFail integerFail padFail binaryFail result fallback : U32) : ssa.SsaBlock :=
  ⟨1#u32, vec [2#u32, 3#u32], vec [
    .Prim (vec [5#u32]) .BsStartMatch (vec [2#u32]) (some startFail),
    .ConstSmall 6#u32 8#i64,
    .Prim (vec [7#u32]) (.BsGet .Integer 1#u32 0#u32) (vec [5#u32, 6#u32]) (some integerFail),
    .ConstSmall 8#u32 3#i64,
    .Prim (vec []) (.BsSkip .Integer 1#u32 0#u32) (vec [5#u32, 8#u32]) (some padFail),
    .Prim (vec [9#u32]) (.BsGet .Binary 8#u32 0#u32) (vec [5#u32, 3#u32]) (some binaryFail),
    .Prim (vec [10#u32]) (.BsTestTail 0#u64) (vec [5#u32]) none],
    .Branch 10#u32 result (vec []) fallback (vec [])⟩

def refused : ssa.SsaBlock :=
  ⟨2#u32, vec [], vec [.ConstSmall 12#u32 (-1)#i64], .Return (vec [12#u32])⟩

def failEdge (id fallback : U32) : ssa.SsaBlock :=
  ⟨id, vec [], vec [], .Jump fallback (vec [])⟩

def accepted : ssa.SsaBlock :=
  ⟨7#u32, vec [], vec [.MakeTuple 11#u32 (vec [7#u32, 9#u32]) false], .Return (vec [11#u32])⟩

def function : ssa.SsaFunction :=
  { echoFn with
    arity := 2#u16
    param_types := vec [.Term, .Term]
    blocks := vec [entry, body 3#u32 4#u32 5#u32 6#u32 7#u32 2#u32, refused,
      failEdge 3#u32 2#u32, failEdge 4#u32 2#u32, failEdge 5#u32 2#u32, failEdge 6#u32 2#u32, accepted]
    val_types := vec (List.replicate 10 .Term ++ [.Bool, .Term, .Term]) }

def compiledProgram : ssa.SsaProgram :=
  { echoCore ClosureCall.atoms with
    functions := vec [function]
    exports := vec [(31#u32, 32#u32, 2#u32, 0#u32)] }

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryHeaderSlice
