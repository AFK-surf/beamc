import BeamcProofs.Sim.BeamToSsa.LiftClosureFixture

/-! A production tuple-arity switch rearranges pairs and triples and rejects
all other inputs using CASE_END. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TupleConstruction

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.program

set_option Elab.async false
set_option maxHeartbeats 2000000

private def element (index : U64) (dest : U32) : beam.BeamInstr :=
  ⟨66#u16, vec [.XReg 0#u32, .Unsigned index, .XReg dest]⟩

private def tupleOf (items : alloc.vec.Vec beam.BeamArg) : beam.BeamInstr :=
  ⟨164#u16, vec [.XReg 0#u32, .List items]⟩

private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩

def beamModule : beam.BeamModule :=
  { TailCall.beamModule with
    code := vec [TailCall.label 1#u64, ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64]⟩,
      TailCall.label 2#u64, ⟨60#u16, vec [.XReg 0#u32, .Label 5#u32,
        .List (vec [.Unsigned 2#u64, .Label 3#u32, .Unsigned 3#u64, .Label 4#u32])]⟩,
      TailCall.label 3#u64, element 0#u64 1#u32, element 1#u64 2#u32,
      tupleOf (vec [.XReg 2#u32, .XReg 1#u32]), ret,
      TailCall.label 4#u64, element 0#u64 1#u32, element 1#u64 2#u32, element 2#u64 3#u32,
      tupleOf (vec [.XReg 3#u32, .XReg 1#u32, .XReg 2#u32]), ret,
      TailCall.label 5#u64, ⟨74#u16, vec [.XReg 0#u32]⟩, ⟨3#u16, vec []⟩]
    max_opcode := 164#u32
    label_count := 6#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def info : ssa.program.FuncInfo := ⟨0#u32, 0#usize, 1#usize, 17#usize, 32#u32, 1#u32⟩

def moduleContext : ssa.program.ModCtx :=
  let none := ssa.program.NONE
  { TailCall.plannedContext with label_func := vec [none, none, 0#u32, none, none, none] }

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

def dispatch (pair triple fallback : U32) : ssa.SsaBlock :=
  ⟨1#u32, vec [1#u32], vec [], .Switch 1#u32 .TupleArity
    (vec [⟨.Small 2#i64, pair, vec [1#u32]⟩, ⟨.Small 3#i64, triple, vec [1#u32]⟩])
    fallback (vec [1#u32])⟩

def pairBlock : ssa.SsaBlock :=
  ⟨2#u32, vec [2#u32], vec [.TupleGet 6#u32 2#u32 0#u32, .TupleGet 7#u32 2#u32 1#u32,
    .MakeTuple 8#u32 (vec [7#u32, 6#u32]) false], .Return (vec [8#u32])⟩

def tripleBlock : ssa.SsaBlock :=
  ⟨3#u32, vec [3#u32], vec [.TupleGet 9#u32 3#u32 0#u32, .TupleGet 10#u32 3#u32 1#u32,
    .TupleGet 11#u32 3#u32 2#u32, .MakeTuple 12#u32 (vec [11#u32, 9#u32, 10#u32]) false],
    .Return (vec [12#u32])⟩

def fallbackBlock : ssa.SsaBlock :=
  ⟨4#u32, vec [4#u32], vec [.ConstAtom 13#u32 beamc_core.abi.ATOM_CASE_CLAUSE, .MakeTuple 14#u32 (vec [13#u32, 4#u32]) false],
    .Raise 2#u64 14#u32⟩

def function : ssa.SsaFunction :=
  { echoFn with
    blocks := vec [entry, dispatch 2#u32 3#u32 4#u32, pairBlock, tripleBlock, fallbackBlock]
    val_types := vec (List.replicate 15 .Term) }

def compiledProgram : ssa.SsaProgram :=
  { echoCore ClosureCall.atoms with
    functions := vec [function]
    exports := vec [(31#u32, 32#u32, 1#u32, 0#u32)] }

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TupleConstruction
