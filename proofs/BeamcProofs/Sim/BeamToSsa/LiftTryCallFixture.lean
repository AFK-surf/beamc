import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoFixture
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program

private def label (n : U64) : beam.BeamInstr := ⟨1#u16, vec [.Unsigned n]⟩
private def info (fn : U32) : beam.BeamInstr := ⟨2#u16, vec [.Atom 0#u32, .Atom fn, .Unsigned 1#u64]⟩
def allocate : beam.BeamInstr := ⟨12#u16, vec [.Unsigned 2#u64, .Unsigned 1#u64]⟩
def save : beam.BeamInstr := ⟨64#u16, vec [.XReg 0#u32, .YReg 0#u32]⟩
def beginTry : beam.BeamInstr := ⟨104#u16, vec [.YReg 1#u32, .Label 3#u32]⟩
def changeArg : beam.BeamInstr := ⟨64#u16, vec [.Nil, .XReg 0#u32]⟩
def call : beam.BeamInstr := ⟨4#u16, vec [.Unsigned 1#u64, .Label 5#u32]⟩
def endTry : beam.BeamInstr := ⟨105#u16, vec [.YReg 1#u32]⟩
def deallocate : beam.BeamInstr := ⟨18#u16, vec [.Unsigned 2#u64]⟩
private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩
def enterCase : beam.BeamInstr := ⟨106#u16, vec [.YReg 1#u32]⟩
def restore : beam.BeamInstr := ⟨64#u16, vec [.YReg 0#u32, .XReg 0#u32]⟩
def add : beam.BeamInstr :=
  ⟨125#u16, vec [.Label 0#u32, .Unsigned 1#u64, .Unsigned 0#u64, .XReg 0#u32,
    .LiteralInt 1#i64, .XReg 0#u32]⟩
def beamModule : beam.BeamModule :=
  { fixture with
    atoms := vec ["m", "f", "g", "load_nif", "erlang", "+"]
    imports := vec [⟨4#u32, 5#u32, 2#u32⟩]
    code := vec [label 1#u64, info 1#u32, label 2#u64, allocate, save, beginTry, changeArg, call, endTry,
      deallocate, ret, label 3#u64, enterCase, restore, deallocate, ret,
      label 4#u64, info 2#u32, label 5#u64, add, ret, ⟨3#u16, vec []⟩]
    max_opcode := 125#u32
    label_count := 6#u32
    function_count := 2#u32 }
def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩


def caller : ssa.SsaFunction :=
  { echoFn with
    blocks := vec [
      ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], .Jump 1#u32 (vec [0#u32])⟩,
      ⟨1#u32, vec [1#u32], vec [.ConstNil 4#u32, .CallDirect (vec [5#u32]) 1#u32 (vec [4#u32]) (some 3#u32)],
        .Return (vec [5#u32])⟩,
      ⟨2#u32, vec [2#u32], vec [.Prim (vec [6#u32, 7#u32, 8#u32]) .GetException (vec []) none],
        .Return (vec [2#u32])⟩,
      ⟨3#u32, vec [], vec [], .Jump 2#u32 (vec [1#u32])⟩]
    val_types := vec [.Term, .Term, .Term, .Term, .Term, .Term, .Term, .Term, .Term] }

def callee : ssa.SsaFunction :=
  { TailCall.callee with
    blocks := vec [echoFn.blocks.val[0],
      ⟨1#u32, vec [1#u32], vec [.ConstSmall 3#u32 1#i64, .Add 4#u32 1#u32 3#u32 none],
        .Return (vec [4#u32])⟩]
    val_types := vec [.Term, .Term, .Term, .Term, .Term] }

def functions : alloc.vec.Vec ssa.SsaFunction := vec [caller, callee]

def pools : alloc.vec.Vec (alloc.vec.Vec ssa.LitNode) := vec [vec [], vec []]

def core (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { echoCore atoms with functions }

def atoms : List String := TailCall.atoms ++ ["+"]

def atomVector : alloc.vec.Vec String := vec atoms (by
  change 36 ≤ Usize.max
  scalar_tac)

def extraAtoms : Array U32 7#usize :=
  Array.make 7#usize [25#u32, 26#u32, 27#u32, 28#u32, 4#u32, 29#u32, 30#u32]

def atomMap : alloc.vec.Vec U32 := vec [31#u32, 32#u32, 33#u32, 34#u32, 25#u32, 35#u32]

def infos : alloc.vec.Vec ssa.program.FuncInfo :=
  vec [⟨0#u32, 0#usize, 1#usize, 16#usize, 32#u32, 1#u32⟩,
    ⟨0#u32, 16#usize, 17#usize, 21#usize, 33#u32, 1#u32⟩]

def moduleContext : ssa.program.ModCtx :=
  let none := ssa.program.NONE
  ⟨31#u32, atomMap, vec [], vec [none, none, 0#u32, none, none, 1#u32], vec [.Bif 25#u32 35#u32]⟩

def plan : LiftPlan :=
  { prog := beamProgram
    ctx := ⟨⟨atomVector,
      vec [26#u32, 35#u32, 28#u32, 5#u32, 6#u32, 12#u32, 13#u32, 15#u32, 14#u32, 7#u32,
      16#u32, 9#u32, 24#u32, 25#u32, 3#u32, 29#u32, 21#u32, 32#u32, 0#u32, 8#u32,
      33#u32, 10#u32, 19#u32, 20#u32, 34#u32, 31#u32, 23#u32, 18#u32, 2#u32, 17#u32,
      22#u32, 1#u32, 27#u32, 11#u32, 4#u32, 30#u32],
      vec [0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 6#u32, 7#u32, 8#u32, 9#u32,
      10#u32, 11#u32, 12#u32, 13#u32, 14#u32, 15#u32, 16#u32, 17#u32, 18#u32, 19#u32,
      20#u32, 21#u32, 22#u32, 23#u32, 24#u32, 25#u32, 26#u32, 27#u32, 28#u32, 4#u32,
      29#u32, 30#u32, 31#u32, 32#u32, 33#u32, 34#u32, 25#u32, 35#u32]⟩,
      extraAtoms, infos, vec [moduleContext]⟩
    literals := vec []
    exports_in_order := vec [(2130303787009#u64, 0#u32)]
    fun_keys := vec [(2130303787009#u64, 0#u32), (2130303787265#u64, 1#u32)]
    records := vec [] }

def input : BeamcCore.Lift.ssa.lift.LiftInput :=
  ⟨plan.ctx.atoms.names.deref, plan.ctx.extra, beamModule, moduleContext, plan.literals.deref⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
