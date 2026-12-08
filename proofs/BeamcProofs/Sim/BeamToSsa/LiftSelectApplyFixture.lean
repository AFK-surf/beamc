import BeamcProofs.Sim.BeamToSsa.LiftClosureFixture

/-! The caller selects between two literal returns and a default block. The
third block takes its module and function atoms from the caller's arguments,
applies the exported echo function, and wraps its returned value in a tuple. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.SelectApply

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.program

private def select : beam.BeamInstr :=
  ⟨59#u16, vec [.XReg 0#u32, .Label 5#u32,
    .List (vec [.LiteralInt 1#i64, .Label 3#u32, .LiteralInt 2#i64, .Label 4#u32])]⟩
private def moveInt (value : I64) : beam.BeamInstr := ⟨64#u16, vec [.LiteralInt value, .XReg 0#u32]⟩
private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩
private def makeTuple : beam.BeamInstr := ⟨164#u16, vec [.XReg 0#u32, .List (vec [.XReg 0#u32])]⟩

def beamModule : beam.BeamModule :=
  { TailCall.beamModule with
    exports := vec [⟨1#u32, 3#u32, 2#u32⟩, ⟨2#u32, 1#u32, 7#u32⟩]
    code := vec [TailCall.label 1#u64, ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 3#u64]⟩,
      TailCall.label 2#u64, select,
      TailCall.label 3#u64, moveInt 11#i64, ret,
      TailCall.label 4#u64, moveInt 22#i64, ret,
      TailCall.label 5#u64, ⟨12#u16, vec [.Unsigned 0#u64, .Unsigned 3#u64]⟩,
      ⟨112#u16, vec [.Unsigned 1#u64]⟩, makeTuple, ⟨18#u16, vec [.Unsigned 0#u64]⟩, ret,
      TailCall.label 6#u64, TailCall.funcInfo 2#u32, TailCall.label 7#u64, ret, ⟨3#u16, vec []⟩]
    max_opcode := 164#u32
    label_count := 8#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def info (isCaller : Bool) : ssa.program.FuncInfo :=
  if isCaller then ⟨0#u32, 0#usize, 1#usize, 16#usize, 32#u32, 3#u32⟩
  else ⟨0#u32, 16#usize, 17#usize, 20#usize, 33#u32, 1#u32⟩

def moduleContext : ssa.program.ModCtx :=
  let noFunction := ssa.program.NONE
  { TailCall.plannedContext with
    label_func := vec [noFunction, noFunction, 0#u32, noFunction, noFunction, noFunction, noFunction, 1#u32] }

def planFromAtoms (table : ssa.atoms.AtomTable) : LiftPlan :=
  { TailCall.planFromAtoms table with
    prog := beamProgram
    ctx := ⟨table, TryCall.extraAtoms, vec [info true, info false], vec [moduleContext]⟩
    exports_in_order := vec [(2130303787011#u64, 0#u32), (2130303787265#u64, 1#u32)]
    fun_keys := vec [(2130303787011#u64, 0#u32), (2130303787265#u64, 1#u32)] }

def input : ssa.lift.LiftInput :=
  ⟨ClosureCall.atoms.deref, TryCall.extraAtoms, beamModule, moduleContext, (vec []).deref⟩

def callerEntry : ssa.SsaBlock :=
  ⟨0#u32, vec [0#u32, 1#u32, 2#u32], vec [.RedsCheck 1#u32], .Jump 1#u32 (vec [0#u32, 1#u32, 2#u32])⟩

def callerSelect : ssa.SsaBlock :=
  ⟨1#u32, vec [3#u32, 4#u32, 5#u32], vec [], .Switch 3#u32 .Exact
    (vec [⟨.Small 1#i64, 2#u32, vec []⟩, ⟨.Small 2#i64, 3#u32, vec []⟩])
    4#u32 (vec [3#u32, 4#u32, 5#u32])⟩

def callerCase (id dst : U32) (value : I64) : ssa.SsaBlock :=
  ⟨id, vec [], vec [.ConstSmall dst value], .Return (vec [dst])⟩

def callerDefault : ssa.SsaBlock :=
  ⟨4#u32, vec [6#u32, 7#u32, 8#u32], vec [
    .CallApply 12#u32 7#u32 8#u32 (vec [6#u32]) none,
    .MakeTuple 13#u32 (vec [12#u32]) false], .Return (vec [13#u32])⟩

def caller : ssa.SsaFunction :=
  { echoFn with
    arity := 3#u16
    param_types := vec [.Term, .Term, .Term]
    blocks := vec [callerEntry, callerSelect, callerCase 2#u32 10#u32 11#i64,
      callerCase 3#u32 11#u32 22#i64, callerDefault]
    val_types := vec (List.replicate 14 .Term) }

def function (isCaller : Bool) : ssa.SsaFunction := if isCaller then caller else TailCall.callee

def functions : alloc.vec.Vec ssa.SsaFunction := vec [caller, TailCall.callee]

def compiledProgram : ssa.SsaProgram :=
  { echoCore ClosureCall.atoms with
    functions := functions
    exports := vec [(31#u32, 32#u32, 3#u32, 0#u32), (31#u32, 33#u32, 1#u32, 1#u32)] }

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.SelectApply
