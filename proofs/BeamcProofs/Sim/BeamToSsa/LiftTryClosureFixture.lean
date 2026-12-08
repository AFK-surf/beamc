import BeamcProofs.Sim.BeamToSsa.LiftClosureFixture

/-! The exported caller saves X1 in Y0 and captures X0 in a zero-argument
closure. The lambda either returns its capture or raises `badmatch` with it. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.program

private def allocate : beam.BeamInstr := ⟨12#u16, vec [.Unsigned 2#u64, .Unsigned 2#u64]⟩
private def save : beam.BeamInstr := ⟨64#u16, vec [.XReg 1#u32, .YReg 0#u32]⟩
private def handlerTuple : beam.BeamInstr :=
  ⟨164#u16, vec [.XReg 0#u32, .List (vec [.YReg 0#u32, .XReg 1#u32])]⟩
private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩

def beamModule (raises : Bool) : beam.BeamModule :=
  { ClosureCall.beamModule with
    exports := vec [⟨1#u32, 2#u32, 2#u32⟩]
    code := vec [
      TailCall.label 1#u64, ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 2#u64]⟩,
      TailCall.label 2#u64, allocate, save, TryCall.beginTry, ClosureCall.makeClosure,
      ClosureCall.invokeClosure, TryCall.endTry, TryCall.deallocate, ret,
      TailCall.label 3#u64, TryCall.enterCase, handlerTuple, TryCall.deallocate, ret,
      TailCall.label 4#u64, TailCall.funcInfo 2#u32, TailCall.label 5#u64,
      (if raises then ⟨72#u16, vec [.XReg 0#u32]⟩ else ret), ⟨3#u16, vec []⟩]
    funs := vec [⟨2#u32, 1#u32, 5#u32, 0#u32, 1#u32, 0#u32⟩]
    label_count := 6#u32 }

def beamProgram (raises : Bool) : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule raises]⟩

def callerInfo : ssa.program.FuncInfo := ⟨0#u32, 0#usize, 1#usize, 16#usize, 32#u32, 2#u32⟩
def calleeInfo : ssa.program.FuncInfo := ⟨0#u32, 16#usize, 17#usize, 20#usize, 33#u32, 1#u32⟩

def moduleContext : ssa.program.ModCtx :=
  { TailCall.plannedContext with label_func := TryCall.moduleContext.label_func }

def planFromAtoms (raises : Bool) (table : ssa.atoms.AtomTable) : LiftPlan :=
  { TailCall.planFromAtoms table with
    prog := beamProgram raises
    ctx := ⟨table, TryCall.extraAtoms, vec [callerInfo, calleeInfo], vec [moduleContext]⟩
    exports_in_order := vec [(2130303787010#u64, 0#u32)]
    fun_keys := vec [(2130303787010#u64, 0#u32), (2130303787265#u64, 1#u32)] }


def info (isCaller : Bool) : ssa.program.FuncInfo := if isCaller then callerInfo else calleeInfo

def input (raises : Bool) : ssa.lift.LiftInput :=
  ⟨ClosureCall.atoms.deref, TryCall.extraAtoms, beamModule raises, moduleContext, (vec []).deref⟩

def callerEntry : ssa.SsaBlock :=
  ⟨0#u32, vec [0#u32, 1#u32], vec [.RedsCheck 1#u32], .Jump 1#u32 (vec [0#u32, 1#u32])⟩

def callerBody (failure : U32) : ssa.SsaBlock :=
  ⟨1#u32, vec [2#u32, 3#u32], vec [
    .MakeFun 6#u32 1#u32 (vec [2#u32]),
    .CallFun 7#u32 6#u32 (vec []) (some failure)], .Return (vec [7#u32])⟩

def callerHandler : ssa.SsaBlock :=
  ⟨2#u32, vec [4#u32], vec [
    .Prim (vec [8#u32, 9#u32, 10#u32]) .GetException (vec []) none,
    .MakeTuple 11#u32 (vec [4#u32, 9#u32]) false], .Return (vec [11#u32])⟩

def caller : ssa.SsaFunction :=
  { echoFn with
    arity := 2#u16
    param_types := vec [.Term, .Term]
    blocks := vec [callerEntry, callerBody 3#u32, callerHandler,
      ⟨3#u32, vec [], vec [], .Jump 2#u32 (vec [3#u32])⟩]
    val_types := vec (List.replicate 12 .Term) }

def calleeBody (raises : Bool) : ssa.SsaBlock :=
  if raises then
    ⟨1#u32, vec [1#u32], vec [
      .ConstAtom 3#u32 7#u32,
      .MakeTuple 4#u32 (vec [3#u32, 1#u32]) false], .Raise 2#u64 4#u32⟩
  else TailCall.callee.blocks.val[1]

def callee (raises : Bool) : ssa.SsaFunction :=
  { TailCall.callee with
    blocks := vec [echoFn.blocks.val[0], calleeBody raises]
    val_types := if raises then vec (List.replicate 5 .Term) else TailCall.callee.val_types }

def function (raises isCaller : Bool) : ssa.SsaFunction := if isCaller then caller else callee raises

def functions (raises : Bool) : alloc.vec.Vec ssa.SsaFunction := vec [caller, callee raises]

def compiledProgram (raises : Bool) : ssa.SsaProgram :=
  { echoCore ClosureCall.atoms with
    functions := functions raises
    exports := vec [(31#u32, 32#u32, 2#u32, 0#u32)] }

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure
