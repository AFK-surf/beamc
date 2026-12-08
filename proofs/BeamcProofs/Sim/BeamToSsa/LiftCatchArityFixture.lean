import BeamcProofs.Sim.BeamToSsa.LiftClosureFixture

/-! A single exported caller selects two tuple arities under `catch`. Either
hit jumps to `catch_end` with an ordinary value. The default block raises a
`badmatch` and reaches the same return block through the catch landing. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.program

private def select : beam.BeamInstr :=
  ⟨60#u16, vec [.XReg 0#u32, .Label 5#u32,
    .List (vec [.Unsigned 2#u64, .Label 3#u32, .Unsigned 3#u64, .Label 4#u32])]⟩
private def moveInt (value : I64) : beam.BeamInstr := ⟨64#u16, vec [.LiteralInt value, .XReg 0#u32]⟩
private def jumpToEnd : beam.BeamInstr := ⟨61#u16, vec [.Label 6#u32]⟩

def beamModule : beam.BeamModule :=
  { TailCall.beamModule with
    code := vec [TailCall.label 1#u64, TailCall.funcInfo 1#u32, TailCall.label 2#u64,
      ⟨12#u16, vec [.Unsigned 1#u64, .Unsigned 1#u64]⟩, ⟨62#u16, vec [.YReg 0#u32, .Label 6#u32]⟩, select,
      TailCall.label 3#u64, moveInt 22#i64, jumpToEnd,
      TailCall.label 4#u64, moveInt 33#i64, jumpToEnd,
      TailCall.label 5#u64, ⟨72#u16, vec [.XReg 0#u32]⟩,
      TailCall.label 6#u64, ⟨63#u16, vec [.YReg 0#u32]⟩, ⟨18#u16, vec [.Unsigned 1#u64]⟩,
      ⟨19#u16, vec []⟩, ⟨3#u16, vec []⟩]
    max_opcode := 72#u32
    label_count := 7#u32
    function_count := 1#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def info : ssa.program.FuncInfo := ⟨0#u32, 0#usize, 1#usize, 18#usize, 32#u32, 1#u32⟩

def moduleContext : ssa.program.ModCtx :=
  let noFunction := ssa.program.NONE
  { TailCall.plannedContext with
    label_func := vec [noFunction, noFunction, 0#u32, noFunction, noFunction, noFunction, noFunction] }

def planFromAtoms (table : ssa.atoms.AtomTable) : LiftPlan :=
  { TailCall.planFromAtoms table with
    prog := beamProgram
    ctx := ⟨table, TryCall.extraAtoms, vec [info], vec [moduleContext]⟩
    fun_keys := vec [(2130303787009#u64, 0#u32)] }

def input : ssa.lift.LiftInput :=
  ⟨ClosureCall.atoms.deref, TryCall.extraAtoms, beamModule, moduleContext, (vec []).deref⟩

def dispatch : ssa.SsaBlock :=
  ⟨1#u32, vec [1#u32], vec [], .Switch 1#u32 .TupleArity
    (vec [⟨.Small 2#i64, 2#u32, vec []⟩, ⟨.Small 3#i64, 3#u32, vec []⟩]) 4#u32 (vec [1#u32])⟩

def hit (id dst : U32) (value : I64) : ssa.SsaBlock :=
  ⟨id, vec [], vec [.ConstSmall dst value], .Jump 5#u32 (vec [dst])⟩

def raiseDefault (fail : U32) : ssa.SsaBlock :=
  ⟨4#u32, vec [2#u32], vec [
    .ConstAtom 7#u32 7#u32, .MakeTuple 8#u32 (vec [7#u32, 2#u32]) false,
    .Prim (vec []) (.Raise 2#u64) (vec [8#u32]) (some fail)], .Unreachable⟩

def handlerReturn : ssa.SsaBlock := ⟨5#u32, vec [3#u32], vec [], .Return (vec [3#u32])⟩

def landing : ssa.SsaBlock :=
  ⟨6#u32, vec [], vec [.Prim (vec [9#u32]) .CatchValue (vec []) none], .Jump 5#u32 (vec [9#u32])⟩

def function : ssa.SsaFunction :=
  { echoFn with
    blocks := vec [echoFn.blocks.val[0], dispatch, hit 2#u32 5#u32 22#i64,
      hit 3#u32 6#u32 33#i64, raiseDefault 6#u32, handlerReturn, landing]
    val_types := vec (List.replicate 10 .Term) }

def compiledProgram : ssa.SsaProgram := { echoCore ClosureCall.atoms with functions := vec [function] }

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity
