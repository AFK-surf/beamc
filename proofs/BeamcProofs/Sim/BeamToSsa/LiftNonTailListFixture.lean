import BeamcProofs.Sim.BeamToSsa.LiftClosureFixture

/-! A non-tail recursive caller saves a list head in Y0 and uses it to build
a tuple with the recursive result. An improper tail raises BADMATCH. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.NonTailList

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.program

private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩

def beamModule : beam.BeamModule :=
  { TailCall.beamModule with
    exports := vec [⟨1#u32, 1#u32, 2#u32⟩]
    code := vec [TailCall.label 1#u64, TailCall.funcInfo 1#u32,
      TailCall.label 2#u64, ⟨56#u16, vec [.Label 3#u32, .XReg 0#u32]⟩,
      ⟨12#u16, vec [.Unsigned 1#u64, .Unsigned 1#u64]⟩,
      ⟨65#u16, vec [.XReg 0#u32, .YReg 0#u32, .XReg 0#u32]⟩,
      ⟨4#u16, vec [.Unsigned 1#u64, .Label 2#u32]⟩,
      ⟨164#u16, vec [.XReg 0#u32, .List (vec [.YReg 0#u32, .XReg 0#u32])]⟩,
      ⟨18#u16, vec [.Unsigned 1#u64]⟩, ret,
      TailCall.label 3#u64, ⟨52#u16, vec [.Label 4#u32, .XReg 0#u32]⟩, ret,
      TailCall.label 4#u64, ⟨72#u16, vec [.XReg 0#u32]⟩, ⟨3#u16, vec []⟩]
    max_opcode := 164#u32
    label_count := 5#u32
    function_count := 1#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def info : ssa.program.FuncInfo := ⟨0#u32, 0#usize, 1#usize, 15#usize, 32#u32, 1#u32⟩

def moduleContext : ssa.program.ModCtx :=
  let none := ssa.program.NONE
  { TailCall.plannedContext with label_func := vec [none, none, 0#u32, none, none] }

def planFromAtoms (table : ssa.atoms.AtomTable) : LiftPlan :=
  { TailCall.planFromAtoms table with
    prog := beamProgram
    ctx := ⟨table, TryCall.extraAtoms, vec [info], vec [moduleContext]⟩
    exports_in_order := vec [(2130303787009#u64, 0#u32)]
    fun_keys := vec [(2130303787009#u64, 0#u32)] }

def input : ssa.lift.LiftInput :=
  ⟨ClosureCall.atoms.deref, TryCall.extraAtoms, beamModule, moduleContext, (vec []).deref⟩

def entry : ssa.SsaBlock :=
  ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], .Jump 1#u32 (vec [0#u32])⟩

def consGuard (fail success : U32) : ssa.SsaBlock :=
  ⟨1#u32, vec [1#u32], vec [.Prim (vec [5#u32]) (.TypeTest .NonEmptyList) (vec [1#u32]) none],
    .Branch 5#u32 success (vec []) fail (vec [1#u32])⟩

def nilGuard (fail success : U32) : ssa.SsaBlock :=
  ⟨2#u32, vec [2#u32], vec [.Prim (vec [10#u32]) (.TypeTest .Nil) (vec [2#u32]) none],
    .Branch 10#u32 success (vec []) fail (vec [2#u32])⟩

def invalid (id : U32) : ssa.SsaBlock :=
  ⟨id, vec [3#u32], vec [.ConstAtom 11#u32 7#u32, .MakeTuple 12#u32 (vec [11#u32, 3#u32]) false],
    .Raise 2#u64 12#u32⟩

def recurse (id : U32) : ssa.SsaBlock :=
  ⟨id, vec [], vec [.ConsHead 6#u32 1#u32, .ConsTail 7#u32 1#u32,
    .CallDirect (vec [8#u32]) 0#u32 (vec [7#u32]) none, .MakeTuple 9#u32 (vec [6#u32, 8#u32]) false],
    .Return (vec [9#u32])⟩

def done (id : U32) : ssa.SsaBlock := ⟨id, vec [], vec [], .Return (vec [2#u32])⟩

def function : ssa.SsaFunction :=
  { echoFn with
    blocks := vec [entry, consGuard 2#u32 4#u32, nilGuard 3#u32 5#u32, invalid 3#u32, recurse 4#u32, done 5#u32]
    val_types := vec [.Term, .Term, .Term, .Term, .Term, .Bool, .Term, .Term, .Term, .Term, .Bool, .Term, .Term] }

def compiledProgram : ssa.SsaProgram := { echoCore ClosureCall.atoms with functions := vec [function] }

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.NonTailList
