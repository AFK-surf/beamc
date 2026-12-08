import BeamcProofs.Sim.BeamToSsa.LiftClosureFixture

/-! One production try filters by the requested exception class. The
matched arm builds a trace, the mismatch re-raises the original raw
exception, and the ordinary continuation closes the try. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ExceptionClasses

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.program

set_option Elab.async false
set_option maxHeartbeats 2000000

private def move (src dest : beam.BeamArg) : beam.BeamInstr :=
  ⟨64#u16, vec [src, dest]⟩

private def deallocate : beam.BeamInstr := ⟨18#u16, vec [.Unsigned 2#u64]⟩

private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩

def beamModule : beam.BeamModule :=
  { TailCall.beamModule with
    exports := vec [⟨1#u32, 4#u32, 2#u32⟩]
    code := vec [TailCall.label 1#u64, ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 4#u64]⟩,
      TailCall.label 2#u64, ⟨12#u16, vec [.Unsigned 2#u64, .Unsigned 4#u64]⟩,
      move (.XReg 3#u32) (.YReg 1#u32), ⟨104#u16, vec [.YReg 0#u32, .Label 3#u32]⟩,
      ⟨161#u16, vec []⟩, ⟨105#u16, vec [.YReg 0#u32]⟩, move (.XReg 1#u32) (.XReg 0#u32),
      deallocate, ret,
      TailCall.label 3#u64, ⟨106#u16, vec [.YReg 0#u32]⟩,
      ⟨43#u16, vec [.Label 4#u32, .XReg 0#u32, .YReg 1#u32]⟩,
      ⟨164#u16, vec [.YReg 1#u32, .List (vec [.XReg 0#u32, .XReg 1#u32, .XReg 2#u32])]⟩,
      move (.XReg 2#u32) (.XReg 0#u32), ⟨160#u16, vec []⟩,
      ⟨164#u16, vec [.XReg 0#u32, .List (vec [.YReg 1#u32, .XReg 0#u32])]⟩, deallocate, ret,
      TailCall.label 4#u64, ⟨108#u16, vec [.XReg 2#u32, .XReg 1#u32]⟩, ⟨3#u16, vec []⟩]
    max_opcode := 164#u32
    label_count := 5#u32
    function_count := 1#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def info : ssa.program.FuncInfo := ⟨0#u32, 0#usize, 1#usize, 22#usize, 32#u32, 4#u32⟩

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

def raiseRaw (fail : U32) : ssa.SsaBlock :=
  ⟨1#u32, vec [4#u32, 5#u32, 6#u32, 7#u32], vec [
    .Prim (vec [12#u32]) .RawRaise (vec [4#u32, 5#u32, 6#u32]) (some fail)], .Return (vec [5#u32])⟩

def classify (yes no : U32) : ssa.SsaBlock :=
  ⟨2#u32, vec [8#u32], vec [
    .Prim (vec [13#u32, 14#u32, 15#u32]) .GetException (vec []) none,
    .Prim (vec [16#u32]) (.Cmp .EqExact) (vec [13#u32, 8#u32]) none],
    .Branch 16#u32 yes (vec []) no (vec [14#u32, 15#u32])⟩

def rethrow : ssa.SsaBlock :=
  ⟨3#u32, vec [9#u32, 10#u32], vec [
    .Prim (vec []) .ReRaise (vec [10#u32, 9#u32]) none], .Unreachable⟩

def caughtEdge (id dest : U32) : ssa.SsaBlock :=
  ⟨id, vec [], vec [], .Jump dest (vec [7#u32])⟩

def materialize : ssa.SsaBlock :=
  ⟨5#u32, vec [], vec [
    .MakeTuple 17#u32 (vec [13#u32, 14#u32, 15#u32]) false,
    .Prim (vec [18#u32]) .BuildStacktrace (vec [15#u32]) none,
    .MakeTuple 19#u32 (vec [17#u32, 18#u32]) false], .Return (vec [19#u32])⟩

def function : ssa.SsaFunction :=
  { echoFn with
    arity := 4#u16
    param_types := vec [.Term, .Term, .Term, .Term]
    blocks := vec [entry, raiseRaw 4#u32, classify 5#u32 3#u32, rethrow, caughtEdge 4#u32 2#u32, materialize]
    val_types := vec (List.replicate 16 .Term ++ [.Bool, .Term, .Term, .Term]) }

def compiledProgram : ssa.SsaProgram :=
  { echoCore ClosureCall.atoms with
    functions := vec [function]
    exports := vec [(31#u32, 32#u32, 4#u32, 0#u32)] }

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ExceptionClasses
