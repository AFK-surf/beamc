import BeamcProofs.Sim.BeamToSsa.LiftClosureFixture

/-! A two-argument tail-recursive BEAM function reverses a list onto an
accumulator and rejects a non-list tail. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ListReverse

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.program

private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩

def beamModule : beam.BeamModule :=
  { TailCall.beamModule with
    exports := vec [⟨1#u32, 2#u32, 2#u32⟩]
    code := vec [TailCall.label 1#u64, ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 2#u64]⟩,
      TailCall.label 2#u64, ⟨56#u16, vec [.Label 3#u32, .XReg 0#u32]⟩,
      ⟨65#u16, vec [.XReg 0#u32, .XReg 2#u32, .XReg 0#u32]⟩,
      ⟨69#u16, vec [.XReg 2#u32, .XReg 1#u32, .XReg 1#u32]⟩,
      ⟨6#u16, vec [.Unsigned 2#u64, .Label 2#u32]⟩,
      TailCall.label 3#u64, ⟨52#u16, vec [.Label 4#u32, .XReg 0#u32]⟩,
      ⟨64#u16, vec [.XReg 1#u32, .XReg 0#u32]⟩, ret,
      TailCall.label 4#u64, ⟨64#u16, vec [.LiteralInt (-1)#i64, .XReg 0#u32]⟩, ret, ⟨3#u16, vec []⟩]
    max_opcode := 69#u32
    label_count := 5#u32
    function_count := 1#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def info : ssa.program.FuncInfo := ⟨0#u32, 0#usize, 1#usize, 14#usize, 32#u32, 2#u32⟩

def moduleContext : ssa.program.ModCtx :=
  let none := ssa.program.NONE
  { TailCall.plannedContext with label_func := vec [none, none, 0#u32, none, none] }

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

def consGuard (fail success : U32) : ssa.SsaBlock :=
  ⟨1#u32, vec [2#u32, 3#u32],
    vec [.Prim (vec [7#u32]) (.TypeTest .NonEmptyList) (vec [2#u32]) none],
    .Branch 7#u32 success (vec []) fail (vec [2#u32, 3#u32])⟩

def nilGuard (fail success : U32) : ssa.SsaBlock :=
  ⟨2#u32, vec [4#u32, 5#u32],
    vec [.Prim (vec [11#u32]) (.TypeTest .Nil) (vec [4#u32]) none],
    .Branch 11#u32 success (vec []) fail (vec [])⟩

def invalid (id : U32) : ssa.SsaBlock :=
  ⟨id, vec [], vec [.ConstSmall 12#u32 (-1)#i64], .Return (vec [12#u32])⟩

def recurse (id : U32) : ssa.SsaBlock :=
  ⟨id, vec [], vec [.ConsHead 8#u32 2#u32, .ConsTail 9#u32 2#u32, .MakeCons 10#u32 8#u32 3#u32],
    .TailCallDirect 0#u32 (vec [9#u32, 10#u32])⟩

def done (id : U32) : ssa.SsaBlock := ⟨id, vec [], vec [], .Return (vec [5#u32])⟩

def function : ssa.SsaFunction :=
  { echoFn with
    arity := 2#u16
    param_types := vec [.Term, .Term]
    blocks := vec [entry, consGuard 2#u32 4#u32, nilGuard 3#u32 5#u32, invalid 3#u32, recurse 4#u32, done 5#u32]
    val_types := vec [.Term, .Term, .Term, .Term, .Term, .Term, .Term,
      .Bool, .Term, .Term, .Term, .Bool, .Term] }

def compiledProgram : ssa.SsaProgram :=
  { echoCore ClosureCall.atoms with
    functions := vec [function]
    exports := vec [(31#u32, 32#u32, 2#u32, 0#u32)] }

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ListReverse
