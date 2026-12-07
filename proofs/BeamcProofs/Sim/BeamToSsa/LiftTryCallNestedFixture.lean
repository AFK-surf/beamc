import BeamcProofs.Sim.BeamToSsa.LiftTryCallFixture
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoFixture
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program

private def label (n : U64) : beam.BeamInstr := ⟨1#u16, vec [.Unsigned n]⟩
private def info (fn : U32) : beam.BeamInstr := ⟨2#u16, vec [.Atom 0#u32, .Atom fn, .Unsigned 1#u64]⟩
private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩

def beamModule : beam.BeamModule :=
  { TryCall.beamModule with
    atoms := vec ["m", "f", "g", "load_nif", "erlang", "+", "h"]
    code := vec [label 1#u64, info 1#u32, label 2#u64, allocate, save, beginTry, changeArg, call,
      endTry, deallocate, ret, label 3#u64, enterCase, restore, deallocate, ret,
      label 4#u64, info 2#u32, label 5#u64, ⟨12#u16, vec [.Unsigned 0#u64, .Unsigned 1#u64]⟩,
      ⟨4#u16, vec [.Unsigned 1#u64, .Label 7#u32]⟩, ⟨18#u16, vec [.Unsigned 0#u64]⟩, ret,
      label 6#u64, info 6#u32, label 7#u64, add, ret, ⟨3#u16, vec []⟩]
    label_count := 8#u32
    function_count := 3#u32 }

def beamProgram : beam.BeamProgram := ⟨vec [beamModule]⟩

def atoms : List String := TryCall.atoms ++ ["h"]

def atomVector : alloc.vec.Vec String := vec atoms (by change 37 ≤ Usize.max; scalar_tac)

def infos : alloc.vec.Vec ssa.program.FuncInfo :=
  vec [TryCall.infos.val[0], ⟨0#u32, 16#usize, 17#usize, 23#usize, 33#u32, 1#u32⟩,
    ⟨0#u32, 23#usize, 24#usize, 28#usize, 36#u32, 1#u32⟩]

def moduleContext : ssa.program.ModCtx :=
  let none := ssa.program.NONE
  { TryCall.moduleContext with
    atom_map := vec [31#u32, 32#u32, 33#u32, 34#u32, 25#u32, 35#u32, 36#u32]
    label_func := vec [none, none, 0#u32, none, none, 1#u32, none, 2#u32] }

def plan : LiftPlan :=
  { TryCall.plan with
    prog := beamProgram
    ctx := { TryCall.plan.ctx with
      atoms := ⟨atomVector,
        vec [26#u32, 35#u32, 28#u32, 5#u32, 6#u32, 12#u32, 13#u32, 15#u32, 14#u32, 7#u32,
          16#u32, 9#u32, 24#u32, 25#u32, 3#u32, 29#u32, 21#u32, 32#u32, 0#u32, 8#u32,
          33#u32, 36#u32, 10#u32, 19#u32, 20#u32, 34#u32, 31#u32, 23#u32, 18#u32, 2#u32,
          17#u32, 22#u32, 1#u32, 27#u32, 11#u32, 4#u32, 30#u32],
        vec [0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 6#u32, 7#u32, 8#u32, 9#u32,
          10#u32, 11#u32, 12#u32, 13#u32, 14#u32, 15#u32, 16#u32, 17#u32, 18#u32, 19#u32,
          20#u32, 21#u32, 22#u32, 23#u32, 24#u32, 25#u32, 26#u32, 27#u32, 28#u32, 4#u32,
          29#u32, 30#u32, 31#u32, 32#u32, 33#u32, 34#u32, 25#u32, 35#u32, 36#u32]⟩
      funcs := infos
      mods := vec [moduleContext] }
    fun_keys := vec [(2130303787009#u64, 0#u32), (2130303787265#u64, 1#u32),
      (2130303788033#u64, 2#u32)] }

def forward : ssa.SsaFunction :=
  { TailCall.callee with
    blocks := vec [echoFn.blocks.val[0],
      ⟨1#u32, vec [1#u32], vec [.CallDirect (vec [3#u32]) 2#u32 (vec [1#u32]) none],
        .Return (vec [3#u32])⟩]
    val_types := vec [.Term, .Term, .Term, .Term] }

def fault : ssa.SsaFunction := { TryCall.callee with id := 2#u32, fun_atom := 36#u32 }

def functions : alloc.vec.Vec ssa.SsaFunction := vec [caller, forward, fault]

def pools : alloc.vec.Vec (alloc.vec.Vec ssa.LitNode) := vec [vec [], vec [], vec []]

def core : ssa.SsaProgram := { TryCall.core atomVector with functions }

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
