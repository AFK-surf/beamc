import BeamcProofs.Sim.BeamToSsa.LiftClosureFixture

/-! An exported f/2 selects a new captured closure when its second argument
is nil, otherwise passing that argument through to the same call site. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.program

set_option Elab.async false
set_option maxHeartbeats 2000000

private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩

def beamModule : beam.BeamModule :=
  { TailCall.beamModule with
    exports := vec [⟨1#u32, 2#u32, 2#u32⟩]
    funs := vec [⟨2#u32, 1#u32, 6#u32, 0#u32, 1#u32, 0#u32⟩]
    code := vec [TailCall.label 1#u64, ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 2#u64]⟩,
      TailCall.label 2#u64, ⟨52#u16, vec [.Label 3#u32, .XReg 1#u32]⟩,
      ClosureCall.makeClosure, ⟨61#u16, vec [.Label 4#u32]⟩,
      TailCall.label 3#u64, ⟨64#u16, vec [.XReg 1#u32, .XReg 0#u32]⟩,
      TailCall.label 4#u64, ClosureCall.invokeClosure, ClosureCall.makeTuple, ret,
      TailCall.label 5#u64, TailCall.funcInfo 2#u32, TailCall.label 6#u64, ret, ⟨3#u16, vec []⟩]
    label_count := 7#u32
    max_opcode := 171#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def info (isCaller : Bool) : ssa.program.FuncInfo :=
  if isCaller then ⟨0#u32, 0#usize, 1#usize, 12#usize, 32#u32, 2#u32⟩
  else ⟨0#u32, 12#usize, 13#usize, 16#usize, 33#u32, 1#u32⟩

def moduleContext : ssa.program.ModCtx :=
  let none := ssa.program.NONE
  { TailCall.plannedContext with label_func := vec [none, none, 0#u32, none, none, none, 1#u32] }

def planFromAtoms (table : ssa.atoms.AtomTable) : LiftPlan :=
  { TailCall.planFromAtoms table with
    prog := beamProgram
    ctx := ⟨table, TryCall.extraAtoms, vec [info true, info false], vec [moduleContext]⟩
    exports_in_order := vec [(2130303787010#u64, 0#u32)]
    fun_keys := vec [(2130303787010#u64, 0#u32), (2130303787265#u64, 1#u32)] }

def input : ssa.lift.LiftInput :=
  ⟨ClosureCall.atoms.deref, TryCall.extraAtoms, beamModule, moduleContext, (vec []).deref⟩

def entry (next : U32) : ssa.SsaBlock :=
  ⟨0#u32, vec [0#u32, 1#u32], vec [.RedsCheck 1#u32], .Jump next (vec [0#u32, 1#u32])⟩

def choose (id localBlock supplied : U32) : ssa.SsaBlock :=
  ⟨id, vec [2#u32, 3#u32], vec [.Prim (vec [7#u32]) (.TypeTest .Nil) (vec [3#u32]) none],
    .Branch 7#u32 localBlock (vec []) supplied (vec [3#u32])⟩

def supplied (id next : U32) : ssa.SsaBlock :=
  ⟨id, vec [4#u32], vec [], .Jump next (vec [4#u32])⟩

def invoke (id : U32) : ssa.SsaBlock :=
  ⟨id, vec [5#u32], vec [.CallFun 9#u32 5#u32 (vec []) none, .ConstSmall 10#u32 7#i64,
    .MakeTuple 11#u32 (vec [9#u32, 10#u32]) false], .Return (vec [11#u32])⟩

def captureBlock (id next : U32) : ssa.SsaBlock :=
  ⟨id, vec [], vec [.MakeFun 8#u32 1#u32 (vec [2#u32])], .Jump next (vec [8#u32])⟩

def caller : ssa.SsaFunction :=
  { echoFn with
    arity := 2#u16
    param_types := vec [.Term, .Term]
    blocks := vec [entry 1#u32, choose 1#u32 4#u32 2#u32, supplied 2#u32 3#u32, invoke 3#u32, captureBlock 4#u32 3#u32]
    val_types := vec [.Term, .Term, .Term, .Term, .Term, .Term, .Term, .Bool, .Term, .Term, .Term, .Term] }

def function (isCaller : Bool) : ssa.SsaFunction := if isCaller then caller else ClosureCall.callee

def functions : alloc.vec.Vec ssa.SsaFunction := vec [caller, ClosureCall.callee]

def compiledProgram : ssa.SsaProgram :=
  { echoCore ClosureCall.atoms with
    functions := functions
    exports := vec [(31#u32, 32#u32, 2#u32, 0#u32)] }

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall
