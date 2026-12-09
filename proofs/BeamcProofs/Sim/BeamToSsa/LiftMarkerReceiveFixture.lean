import BeamcProofs.Sim.BeamToSsa.LiftTryCallFixture
import BeamcProofs.Sim.BeamToSsa.LiftEchoRows
import BeamcProofs.Sim.BeamToSsa.LiftFunction

/-! A selective scan after a receive marker. A five-millisecond timeout returns zero. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

private def label (n : U64) : beam.BeamInstr := ⟨1#u16, vec [.Unsigned n]⟩
private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩

def beamModule : beam.BeamModule :=
  { fixture with
    exports := vec [⟨1#u32, 1#u32, 2#u32⟩]
    code := vec [
      label 1#u64, ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64]⟩,
      label 2#u64,
      ⟨175#u16, vec [.XReg 1#u32]⟩,
      ⟨173#u16, vec [.XReg 1#u32, .XReg 0#u32]⟩,
      ⟨176#u16, vec [.XReg 0#u32]⟩,
      ⟨174#u16, vec [.XReg 0#u32]⟩,
      label 3#u64, ⟨23#u16, vec [.Label 5#u32, .XReg 0#u32]⟩,
      ⟨43#u16, vec [.Label 4#u32, .XReg 0#u32, .LiteralInt 7#i64]⟩,
      ⟨21#u16, vec []⟩, ret,
      label 4#u64, ⟨24#u16, vec [.Label 3#u32]⟩,
      label 5#u64, ⟨26#u16, vec [.Label 3#u32, .LiteralInt 5#i64]⟩,
      ⟨64#u16, vec [.LiteralInt 0#i64, .XReg 0#u32]⟩, ret, ⟨3#u16, vec []⟩]
    max_opcode := 176#u32
    label_count := 6#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩
def info : ssa.program.FuncInfo := ⟨0#u32, 0#usize, 1#usize, 18#usize, 32#u32, 1#u32⟩

def moduleContext : ssa.program.ModCtx :=
  let none := ssa.program.NONE
  ⟨31#u32, vec [31#u32, 32#u32, 33#u32], vec [], vec [none, none, 0#u32, none, none, none], vec []⟩

def atoms : alloc.vec.Vec String := vec echoAtoms (by change 34 ≤ Usize.max; scalar_tac)

def entry (target : U32) : ssa.SsaBlock :=
  ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], .Jump target (vec [0#u32])⟩

def mark (id next : U32) : ssa.SsaBlock :=
  ⟨id, vec [1#u32], vec [
    .Prim (vec [3#u32]) .RecvMarkerReserve (vec []) none,
    .Prim (vec []) .RecvMarkerBind (vec [3#u32, 1#u32]) none,
    .Prim (vec []) .RecvMarkerUse (vec [1#u32]) none,
    .Prim (vec []) .RecvMarkerClear (vec [1#u32]) none],
    .Jump next (vec [])⟩

def peek (id yes no : U32) (loopHeader : Bool) : ssa.SsaBlock :=
  ⟨id, vec [], (if loopHeader then vec [.RedsCheck 1#u32, .RecvPeek 4#u32 5#u32]
    else vec [.RecvPeek 4#u32 5#u32]),
    .Branch 5#u32 yes (vec []) no (vec [])⟩

def skip (id loop : U32) : ssa.SsaBlock :=
  ⟨id, vec [], vec [.Prim (vec []) .RecvNext (vec []) none], .Jump loop (vec [])⟩

def wait (id loop expired : U32) : ssa.SsaBlock :=
  ⟨id, vec [], vec [.ConstSmall 8#u32 5#i64,
    .Prim (vec []) .CheckTimeout (vec [8#u32]) none, .RecvWait (some 8#u32) (some expired)],
    .Jump loop (vec [])⟩

def compare (id yes no : U32) : ssa.SsaBlock :=
  ⟨id, vec [], vec [.ConstSmall 6#u32 7#i64,
    .Prim (vec [7#u32]) (.Cmp .EqExact) (vec [4#u32, 6#u32]) none],
    .Branch 7#u32 yes (vec []) no (vec [])⟩

def take (id : U32) : ssa.SsaBlock := ⟨id, vec [], vec [.RecvRemove], .Return (vec [4#u32])⟩
def expired (id : U32) : ssa.SsaBlock :=
  ⟨id, vec [], vec [.ConstSmall 9#u32 0#i64], .Return (vec [9#u32])⟩

def function : ssa.SsaFunction :=
  { echoFn with
    arity := 1#u16
    param_types := vec [.Term]
    blocks := vec [entry 1#u32, mark 1#u32 2#u32, peek 2#u32 5#u32 4#u32 true,
      skip 3#u32 2#u32, wait 4#u32 2#u32 7#u32, compare 5#u32 6#u32 3#u32,
      take 6#u32, expired 7#u32]
    val_types := vec [.Term, .Term, .Term, .Term, .Term, .Bool, .Term, .Bool, .Term, .Term] }

def compiledProgram : ssa.SsaProgram :=
  { echoCore atoms with
    functions := vec [function]
    exports := vec [(31#u32, 32#u32, 1#u32, 0#u32)] }

def input : ssa.lift.LiftInput :=
  ⟨atoms.deref, TryCall.extraAtoms, beamModule, moduleContext, (vec []).deref⟩

def labels : alloc.vec.Vec U32 := vec (List.replicate 6 ssa.program.NONE)

def split : FnLift :=
  { LiftFunction.initialState input info labels with
    lit_base := 0#u32
    bstart := vec [0#usize, 2#usize, 7#usize, 12#usize, 14#usize]
    bend := vec [2#usize, 7#usize, 12#usize, 14#usize, 18#usize]
    label_block := vec [ssa.program.NONE, 0#u32, 1#u32, 2#u32, 3#u32, 4#u32] }

def layout : FnLift := { split with lay := ⟨3#u32, 0#u32, 0#u32⟩ }

theorem analyze :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize input.m.label_count) ssa.program.NONE = ok labels ∧
    FnLift.split_blocks (LiftFunction.initialState input info labels) input = ok (.Ok (), split) ∧
    FnLift.compute_layout split input = ok layout := by
  refine ⟨?_, ?_, ?_⟩
  all_goals rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive
