import BeamcProofs.Sim.BeamToSsa.LiftClosureFixture
import BeamcProofs.Sim.BeamToSsa.LiftAtomOrderEvaluation

/-! An exported binary constructor prepends one integer byte to a requested
prefix of a bitstring. Construction failure branches without writing X0. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryCreate

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.program
open scoped Evaluation AtomOrdering.AtomComparison

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def construct : beam.BeamInstr :=
  ⟨177#u16, vec [.Label 3#u32, .Unsigned 0#u64, .Unsigned 3#u64, .Unsigned 1#u64, .XReg 0#u32,
    .List (vec [
      .Atom 3#u32, .Unsigned 1#u64, .Unsigned 1#u64, .Nil, .XReg 0#u32, .LiteralInt 8#i64,
      .Atom 4#u32, .Unsigned 2#u64, .Unsigned 1#u64, .Nil, .XReg 1#u32, .XReg 2#u32])]⟩

private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩

def beamModule : beam.BeamModule :=
  { TailCall.beamModule with
    atoms := vec ["m", "f", "load_nif", "integer", "binary"]
    exports := vec [⟨1#u32, 3#u32, 2#u32⟩]
    code := vec [TailCall.label 1#u64, ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 3#u64]⟩,
      TailCall.label 2#u64, construct, ret, TailCall.label 3#u64,
      ⟨64#u16, vec [.LiteralInt (-1)#i64, .XReg 0#u32]⟩, ret, ⟨3#u16, vec []⟩]
    max_opcode := 177#u32
    label_count := 4#u32
    function_count := 1#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def atoms : alloc.vec.Vec String := vec (echoAtoms ++ ["integer", "binary"]) (by
  change 36 ≤ Usize.max
  scalar_tac)

def info : ssa.program.FuncInfo := ⟨0#u32, 0#usize, 1#usize, 8#usize, 32#u32, 3#u32⟩

def moduleContext : ssa.program.ModCtx :=
  let none := ssa.program.NONE
  { TailCall.plannedContext with
    atom_map := vec [31#u32, 32#u32, 33#u32, 34#u32, 35#u32]
    label_func := vec [none, none, 0#u32, none] }

def planFromAtoms (table : ssa.atoms.AtomTable) : LiftPlan :=
  { TailCall.planFromAtoms table with
    prog := beamProgram
    ctx := ⟨table, TryCall.extraAtoms, vec [info], vec [moduleContext]⟩
    exports_in_order := vec [(2130303787011#u64, 0#u32)]
    fun_keys := vec [(2130303787011#u64, 0#u32)] }

def input : ssa.lift.LiftInput :=
  ⟨atoms.deref, TryCall.extraAtoms, beamModule, moduleContext, (vec []).deref⟩

def entry : ssa.SsaBlock :=
  ⟨0#u32, vec [0#u32, 1#u32, 2#u32], vec [.RedsCheck 1#u32],
    .Jump 1#u32 (vec [0#u32, 1#u32, 2#u32])⟩

def segments : alloc.vec.Vec ssa.BsSegment :=
  vec [⟨.Integer, 1#u32, 0#u32, vec []⟩, ⟨.Binary, 1#u32, 0#u32, vec []⟩]

def body (fail : U32) : ssa.SsaBlock :=
  ⟨1#u32, vec [3#u32, 4#u32, 5#u32], vec [.ConstSmall 7#u32 8#i64,
    .Prim (vec [8#u32]) (.BsCreateBin 1#u32 segments) (vec [3#u32, 7#u32, 4#u32, 5#u32]) (some fail)],
    .Return (vec [8#u32])⟩

def failure : ssa.SsaBlock :=
  ⟨2#u32, vec [], vec [.ConstSmall 9#u32 (-1)#i64], .Return (vec [9#u32])⟩

def failureEdge : ssa.SsaBlock := ⟨3#u32, vec [], vec [], .Jump 2#u32 (vec [])⟩

def function : ssa.SsaFunction :=
  { echoFn with
    arity := 3#u16
    param_types := vec [.Term, .Term, .Term]
    blocks := vec [entry, body 3#u32, failure, failureEdge]
    val_types := vec (List.replicate 10 .Term) }

def compiledProgram : ssa.SsaProgram :=
  { echoCore atoms with
    functions := vec [function]
    exports := vec [(31#u32, 32#u32, 3#u32, 0#u32)] }

/-- The duplicate seed of `undefined` is retained until atom deduplication. -/
def appearances : alloc.vec.Vec String :=
  vec (echoAtoms.take 29 ++ ["undefined", "error_handler", "undefined_function"] ++ beamModule.atoms.val)
    (by change 37 ≤ Usize.max; scalar_tac)

def emptySortBuffer : alloc.vec.Vec U32 := vec (List.replicate 37 0#u32) (by
  change 37 ≤ Usize.max
  scalar_tac)

def order1 : alloc.vec.Vec U32 :=
  vec [0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 6#u32, 7#u32, 8#u32, 9#u32,
    10#u32, 11#u32, 12#u32, 13#u32, 14#u32, 15#u32, 16#u32, 17#u32, 18#u32, 19#u32,
    20#u32, 21#u32, 22#u32, 23#u32, 24#u32, 25#u32, 26#u32, 27#u32, 28#u32, 29#u32,
    30#u32, 31#u32, 32#u32, 33#u32, 34#u32, 35#u32, 36#u32]

def order2 : alloc.vec.Vec U32 :=
  vec [0#u32, 1#u32, 3#u32, 2#u32, 5#u32, 4#u32, 6#u32, 7#u32, 9#u32, 8#u32,
    10#u32, 11#u32, 12#u32, 13#u32, 15#u32, 14#u32, 16#u32, 17#u32, 19#u32, 18#u32,
    21#u32, 20#u32, 23#u32, 22#u32, 24#u32, 25#u32, 26#u32, 27#u32, 28#u32, 29#u32,
    30#u32, 31#u32, 33#u32, 32#u32, 35#u32, 34#u32, 36#u32]

abbrev MergePass (src buffer next : alloc.vec.Vec U32) (width nextWidth : Usize) : Prop :=
  ssa.atoms.sort_by_name_loop0.body appearances.deref 37#usize src.deref buffer width =
    ok (.cont (next.deref, next, nextWidth))

theorem mergePass_of_buffer {src buffer next : alloc.vec.Vec U32} {width nextWidth : Usize}
    (active : width < 37#usize) (srcLen : src.val.length = 37)
    (nextLen : next.val.length = 37)
    (merged : ssa.atoms.sort_by_name_loop0_loop0 src.deref appearances.deref
      37#usize buffer width 0#usize = ok next)
    (doubled : width * 2#usize = ok nextWidth) :
    MergePass src buffer next width nextWidth := by
  have copied := AtomOrdering.copyBuffer next src.deref 37#usize 0#usize
    (by simpa using nextLen) (by simpa using srcLen) (by simp)
  simp only [MergePass, ssa.atoms.sort_by_name_loop0.body, ite_eq_left active, merged,
    bind_ok, copied, doubled]

private theorem sort_round_1_32 (bits : System.Platform.numBits = 32) :
    MergePass order1 emptySortBuffer order2 1#usize 2#usize := by
  apply mergePass_of_buffer (by with_unfolding_all decide) (by rfl) (by rfl)
  · conv_lhs => cbv
    with_unfolding_all rfl
  · conv_lhs => cbv
    with_unfolding_all rfl

private theorem sort_round_1_64 (bits : System.Platform.numBits = 64) :
    MergePass order1 emptySortBuffer order2 1#usize 2#usize := by
  apply mergePass_of_buffer (by with_unfolding_all decide) (by rfl) (by rfl)
  · conv_lhs => cbv
    with_unfolding_all rfl
  · conv_lhs => cbv
    with_unfolding_all rfl

theorem sort_round_1 : MergePass order1 emptySortBuffer order2 1#usize 2#usize :=
  System.Platform.numBits_eq.elim sort_round_1_32 sort_round_1_64

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryCreate
