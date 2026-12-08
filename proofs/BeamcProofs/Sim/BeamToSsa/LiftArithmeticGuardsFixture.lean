import BeamcProofs.Sim.BeamToSsa.LiftClosureFixture
import BeamcProofs.Sim.BeamToSsa.LiftAtomOrderEvaluation

/-! A production f/2 computes three integer arithmetic results, then
selects one through three comparison guards. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.program
open scoped Evaluation AtomOrdering.AtomComparison

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩

private def arith (live index : U64) (dest : U32) : beam.BeamInstr :=
  ⟨125#u16, vec [.Label 0#u32, .Unsigned live, .Unsigned index, .XReg 0#u32, .XReg 1#u32, .XReg dest]⟩

private def guard (opcode : U16) (label reg : U32) : beam.BeamInstr :=
  ⟨opcode, vec [.Label label, .XReg reg, .LiteralInt 0#i64]⟩

private def moveResult (reg : U32) : beam.BeamInstr := ⟨64#u16, vec [.XReg reg, .XReg 0#u32]⟩

def beamModule : beam.BeamModule :=
  { TailCall.beamModule with
    atoms := vec ["m", "f", "load_nif", "erlang", "+", "-", "*"]
    exports := vec [⟨1#u32, 2#u32, 2#u32⟩]
    imports := vec [⟨3#u32, 4#u32, 2#u32⟩, ⟨3#u32, 5#u32, 2#u32⟩, ⟨3#u32, 6#u32, 2#u32⟩]
    code := vec [TailCall.label 1#u64, ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 2#u64]⟩,
      TailCall.label 2#u64, arith 2#u64 0#u64 2#u32, arith 3#u64 1#u64 3#u32, arith 4#u64 2#u64 4#u32,
      guard 39#u16 3#u32 0#u32, moveResult 2#u32, ret,
      TailCall.label 3#u64, guard 40#u16 4#u32 1#u32, moveResult 3#u32, ret,
      TailCall.label 4#u64, guard 43#u16 5#u32 0#u32, moveResult 2#u32, ret,
      TailCall.label 5#u64, moveResult 4#u32, ret, ⟨3#u16, vec []⟩]
    max_opcode := 125#u32
    label_count := 6#u32
    function_count := 1#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def atoms : alloc.vec.Vec String := vec (echoAtoms ++ ["+", "-", "*"]) (by
  change 37 ≤ Usize.max
  scalar_tac)

def info : ssa.program.FuncInfo := ⟨0#u32, 0#usize, 1#usize, 20#usize, 32#u32, 2#u32⟩

def moduleContext : ssa.program.ModCtx :=
  let none := ssa.program.NONE
  { TailCall.plannedContext with
    atom_map := vec [31#u32, 32#u32, 33#u32, 25#u32, 34#u32, 35#u32, 36#u32]
    label_func := vec [none, none, 0#u32, none, none, none]
    imports := vec [.Bif 25#u32 34#u32, .Bif 25#u32 35#u32, .Bif 25#u32 36#u32] }

def planFromAtoms (table : ssa.atoms.AtomTable) : LiftPlan :=
  { TailCall.planFromAtoms table with
    prog := beamProgram
    ctx := ⟨table, TryCall.extraAtoms, vec [info], vec [moduleContext]⟩
    exports_in_order := vec [(2130303787010#u64, 0#u32)]
    fun_keys := vec [(2130303787010#u64, 0#u32)] }

def input : ssa.lift.LiftInput := ⟨atoms.deref, TryCall.extraAtoms, beamModule, moduleContext, (vec []).deref⟩

def entry (next : U32) : ssa.SsaBlock :=
  ⟨0#u32, vec [0#u32, 1#u32], vec [.RedsCheck 1#u32], .Jump next (vec [0#u32, 1#u32])⟩

def less (id yes no : U32) : ssa.SsaBlock :=
  ⟨id, vec [2#u32, 3#u32], vec [
    .Add 14#u32 2#u32 3#u32 none, .Sub 15#u32 2#u32 3#u32 none, .Mul 16#u32 2#u32 3#u32 none,
    .ConstSmall 17#u32 0#i64, .Prim (vec [18#u32]) (.Cmp .Lt) (vec [2#u32, 17#u32]) none],
    .Branch 18#u32 yes (vec []) no (vec [2#u32, 3#u32, 14#u32, 15#u32, 16#u32])⟩

def nonnegative (id yes no : U32) : ssa.SsaBlock :=
  ⟨id, vec [4#u32, 5#u32, 6#u32, 7#u32, 8#u32],
    vec [.ConstSmall 19#u32 0#i64, .Prim (vec [20#u32]) (.Cmp .Ge) (vec [5#u32, 19#u32]) none],
    .Branch 20#u32 yes (vec []) no (vec [4#u32, 6#u32, 8#u32])⟩

def equal (id yes no : U32) : ssa.SsaBlock :=
  ⟨id, vec [9#u32, 10#u32, 11#u32],
    vec [.ConstSmall 21#u32 0#i64, .Prim (vec [22#u32]) (.Cmp .EqExact) (vec [9#u32, 21#u32]) none],
    .Branch 22#u32 yes (vec []) no (vec [11#u32])⟩

def resultBlock (id value : U32) (params : alloc.vec.Vec U32 := vec []) : ssa.SsaBlock :=
  ⟨id, params, vec [], .Return (vec [value])⟩

def function : ssa.SsaFunction :=
  { echoFn with
    arity := 2#u16
    param_types := vec [.Term, .Term]
    blocks := vec [entry 1#u32, less 1#u32 5#u32 2#u32, nonnegative 2#u32 6#u32 3#u32,
      equal 3#u32 7#u32 4#u32, resultBlock 4#u32 12#u32 (vec [12#u32]),
      resultBlock 5#u32 14#u32, resultBlock 6#u32 7#u32, resultBlock 7#u32 10#u32]
    val_types := vec (List.replicate 18 .Term ++ [.Bool, .Term, .Bool, .Term, .Bool]) }

def compiledProgram : ssa.SsaProgram :=
  { echoCore atoms with
    functions := vec [function]
    exports := vec [(31#u32, 32#u32, 2#u32, 0#u32)] }

/-- The duplicate seed of `undefined` is retained until atom deduplication. -/
def appearances : alloc.vec.Vec String :=
  vec (echoAtoms.take 29 ++ ["undefined", "error_handler", "undefined_function"] ++ beamModule.atoms.val)
    (by change 39 ≤ Usize.max; scalar_tac)

def emptySortBuffer : alloc.vec.Vec U32 := vec (List.replicate 39 0#u32) (by
  change 39 ≤ Usize.max
  scalar_tac)

def order1 : alloc.vec.Vec U32 :=
  vec [0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 6#u32, 7#u32, 8#u32, 9#u32,
    10#u32, 11#u32, 12#u32, 13#u32, 14#u32, 15#u32, 16#u32, 17#u32, 18#u32, 19#u32,
    20#u32, 21#u32, 22#u32, 23#u32, 24#u32, 25#u32, 26#u32, 27#u32, 28#u32, 29#u32,
    30#u32, 31#u32, 32#u32, 33#u32, 34#u32, 35#u32, 36#u32, 37#u32, 38#u32]

def order2 : alloc.vec.Vec U32 :=
  vec [0#u32, 1#u32, 3#u32, 2#u32, 5#u32, 4#u32, 6#u32, 7#u32, 9#u32, 8#u32,
    10#u32, 11#u32, 12#u32, 13#u32, 15#u32, 14#u32, 16#u32, 17#u32, 19#u32, 18#u32,
    21#u32, 20#u32, 23#u32, 22#u32, 24#u32, 25#u32, 26#u32, 27#u32, 28#u32, 29#u32,
    30#u32, 31#u32, 33#u32, 32#u32, 35#u32, 34#u32, 36#u32, 37#u32, 38#u32]

abbrev MergePass (src buffer next : alloc.vec.Vec U32) (width nextWidth : Usize) : Prop :=
  ssa.atoms.sort_by_name_loop0.body appearances.deref 39#usize src.deref buffer width =
    ok (.cont (next.deref, next, nextWidth))

theorem mergePass_of_buffer {src buffer next : alloc.vec.Vec U32} {width nextWidth : Usize}
    (active : width < 39#usize) (srcLen : src.val.length = 39)
    (nextLen : next.val.length = 39)
    (merged : ssa.atoms.sort_by_name_loop0_loop0 src.deref appearances.deref
      39#usize buffer width 0#usize = ok next)
    (doubled : width * 2#usize = ok nextWidth) :
    MergePass src buffer next width nextWidth := by
  have copied := AtomOrdering.copyBuffer next src.deref 39#usize 0#usize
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

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards
