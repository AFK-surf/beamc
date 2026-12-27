import BeamcProofs.Top.Rt.Data
import BeamcProofs.Sim.BeamToSsa.LiftFunction

/-!
# The lift hop's witness: the states of the function lifts

For each function `k`, `fk.split` … `fk.ready` are the states of the analysis, `fk.scheduled` the state the block
loop starts from and `fk.afterN` the state after block `N`, each as its difference from the one before.
Printed by `DiffFuzzMain/LiftRunData.lean`, which runs the extracted stages on `tests/fixtures/rt/rt.beam` outside the
kernel. Nothing is taken on trust: each value is a side of an equation that the kernel checks in `Top/Rt`.
-/

namespace BeamcProofs.Top.Rt.States

open Aeneas Aeneas.Std BeamcCore.Opt
open BeamcCore.Opt.ssa BeamcCore.Opt.ssa.program BeamcCore.Lift.ssa.program BeamcCore.Lift.ssa.lift
open BeamcProofs.Sim.BeamToSsa BeamcProofs.Top.Rt.Data
open BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture (vec)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-- The empty label table. -/
def labels : alloc.vec.Vec U32 := vec (List.replicate 12 none_)

def f0.split : FnLift :=
  { LiftFunction.initialState input info0 labels with
    lit_base :=
      0#u32
    bstart :=
      (vec [0#usize, 3#usize, 11#usize, 13#usize, 18#usize])
    bend :=
      (vec [3#usize, 11#usize, 13#usize, 18#usize, 24#usize])
    label_block :=
      (vec [none_, 0#u32, 1#u32, 2#u32, 3#u32, 4#u32, none_, none_, none_, none_, none_, none_]) }

def f0.layout : FnLift :=
  { f0.split with
    lay :=
      (Layout.mk 3#u32 1#u32 0#u32) }

def f0.effects : FnLift :=
  { f0.layout with
    effs :=
      (vec [(Eff.mk (vec []) (vec []) (vec []) false false 0#u32 (vec []) false none false false none none),
      (Eff.mk (vec []) (vec []) (vec []) false false 0#u32 (vec []) false none false false none none), (Eff.mk
      (vec []) (vec []) (vec []) false false 0#u32 (vec []) false none false true none none), (Eff.mk (vec [])
      (vec []) (vec []) false false 0#u32 (vec []) false none false false none none), (Eff.mk (vec []) (vec [])
      (vec []) false true 0#u32 (vec []) false none false false none none), (Eff.mk (vec []) (vec [3#u32]) (vec
      []) false false 0#u32 (vec []) false none false false (some (0#u32, (3#u32, false))) none), (Eff.mk (vec
      []) (vec []) (vec []) false false 0#u32 (vec []) false none false false none none), (Eff.mk (vec [0#u32])
      (vec [0#u32]) (vec []) true false 0#u32 (vec []) true none false false none none), (Eff.mk (vec []) (vec
      []) (vec [3#u32]) false false 0#u32 (vec []) false none false false none (some 0#u32)), (Eff.mk (vec [])
      (vec []) (vec []) false true 0#u32 (vec []) false none false false none none), (Eff.mk (vec [0#u32]) (vec
      []) (vec []) false false 0#u32 (vec []) false none false true none none), (Eff.mk (vec []) (vec []) (vec
      []) false false 0#u32 (vec []) false none false false none none), (Eff.mk (vec []) (vec [0#u32, 1#u32,
      2#u32]) (vec [3#u32]) true false 0#u32 (vec []) false none false false none (some 0#u32)), (Eff.mk (vec
      []) (vec []) (vec []) false false 0#u32 (vec []) false none false false none none), (Eff.mk (vec []) (vec
      [0#u32]) (vec []) false false 0#u32 (vec [5#u32]) false none false false none none), (Eff.mk (vec []) (vec
      []) (vec []) false false 0#u32 (vec []) false none false false none none), (Eff.mk (vec []) (vec []) (vec
      []) false true 0#u32 (vec []) false none false false none none), (Eff.mk (vec [0#u32]) (vec []) (vec [])
      false false 0#u32 (vec []) false none false true none none), (Eff.mk (vec []) (vec []) (vec []) false
      false 0#u32 (vec []) false none false false none none), (Eff.mk (vec []) (vec []) (vec []) false false
      0#u32 (vec [4#u32]) true none false false none none), (Eff.mk (vec []) (vec []) (vec []) false false 0#u32
      (vec []) false none false false none none), (Eff.mk (vec []) (vec [0#u32]) (vec []) false false 0#u32 (vec
      []) false none false false none none), (Eff.mk (vec []) (vec []) (vec []) false true 0#u32 (vec []) false
      none false false none none), (Eff.mk (vec [0#u32]) (vec []) (vec []) false false 0#u32 (vec []) false none
      false true none none)]) }

def f0.pruned : FnLift := f0.effects

def f0.handled : FnLift :=
  { f0.pruned with
    entry_state :=
      (vec [(some (vec [])), (some (vec [])), (some (vec [(0#u32, (3#u32, false))])), (some (vec [])), (some
      (vec []))]) }

def f0.ready : FnLift :=
  { f0.handled with
    live :=
      (vec [0#u64, 1#u64, 0#u64, 0#u64, 0#u64]) }

def f0.scheduled : FnLift :=
  { f0.ready with
    blocks :=
      (vec [(SsaBlock.mk 0#u32 (vec [0#u32]) (vec [(.RedsCheck 1#u32)]) (.Jump 2#u32 (vec [0#u32]))),
      (SsaBlock.mk 1#u32 (vec []) (vec []) .Unreachable), (SsaBlock.mk 2#u32 (vec [1#u32]) (vec [])
      .Unreachable), (SsaBlock.mk 3#u32 (vec []) (vec []) .Unreachable), (SsaBlock.mk 4#u32 (vec []) (vec [])
      .Unreachable), (SsaBlock.mk 5#u32 (vec []) (vec []) .Unreachable)])
    val_types :=
      (vec [.Term, .Term])
    ssa_of :=
      (vec [1#u32, 2#u32, 3#u32, 4#u32, 5#u32])
    param_regs :=
      (vec [(vec []), (vec [0#u32]), (vec []), (vec []), (vec [])])
    regs :=
      (vec [(some 0#u32), none, none, none]) }

def f0.after0 : FnLift :=
  { f0.scheduled with
    blocks :=
      (vec [(SsaBlock.mk 0#u32 (vec [0#u32]) (vec [(.RedsCheck 1#u32)]) (.Jump 2#u32 (vec [0#u32]))),
      (SsaBlock.mk 1#u32 (vec []) (vec [(.Line 6#u32), (.ConstAtom 2#u32 8#u32)]) (.Raise 2#u64 2#u32)),
      (SsaBlock.mk 2#u32 (vec [1#u32]) (vec []) .Unreachable), (SsaBlock.mk 3#u32 (vec []) (vec [])
      .Unreachable), (SsaBlock.mk 4#u32 (vec []) (vec []) .Unreachable), (SsaBlock.mk 5#u32 (vec []) (vec [])
      .Unreachable)])
    val_types :=
      (vec [.Term, .Term, .Term])
    regs :=
      (vec [none, none, none, none]) }

def f0.after1 : FnLift :=
  { f0.after0 with
    blocks :=
      (vec [(SsaBlock.mk 0#u32 (vec [0#u32]) (vec [(.RedsCheck 1#u32)]) (.Jump 2#u32 (vec [0#u32]))),
      (SsaBlock.mk 1#u32 (vec []) (vec [(.Line 6#u32), (.ConstAtom 2#u32 8#u32)]) (.Raise 2#u64 2#u32)),
      (SsaBlock.mk 2#u32 (vec [1#u32]) (vec [(.Line 7#u32), (.CallDirect (vec [3#u32]) 1#u32 (vec [1#u32]) (some
      6#u32))]) (.Return (vec [3#u32]))), (SsaBlock.mk 3#u32 (vec []) (vec []) .Unreachable), (SsaBlock.mk 4#u32
      (vec []) (vec []) .Unreachable), (SsaBlock.mk 5#u32 (vec []) (vec []) .Unreachable), (SsaBlock.mk 6#u32
      (vec []) (vec []) (.Jump 3#u32 (vec [])))])
    val_types :=
      (vec [.Term, .Term, .Term, .Term])
    regs :=
      (vec [(some 3#u32), none, none, none]) }

def f0.after2 : FnLift :=
  { f0.after1 with
    blocks :=
      (vec [(SsaBlock.mk 0#u32 (vec [0#u32]) (vec [(.RedsCheck 1#u32)]) (.Jump 2#u32 (vec [0#u32]))),
      (SsaBlock.mk 1#u32 (vec []) (vec [(.Line 6#u32), (.ConstAtom 2#u32 8#u32)]) (.Raise 2#u64 2#u32)),
      (SsaBlock.mk 2#u32 (vec [1#u32]) (vec [(.Line 7#u32), (.CallDirect (vec [3#u32]) 1#u32 (vec [1#u32]) (some
      6#u32))]) (.Return (vec [3#u32]))), (SsaBlock.mk 3#u32 (vec []) (vec [(.Prim (vec [4#u32, 5#u32, 6#u32])
      .GetException (vec []) none)]) (.Jump 4#u32 (vec []))), (SsaBlock.mk 4#u32 (vec []) (vec [])
      .Unreachable), (SsaBlock.mk 5#u32 (vec []) (vec []) .Unreachable), (SsaBlock.mk 6#u32 (vec []) (vec [])
      (.Jump 3#u32 (vec [])))])
    val_types :=
      (vec [.Term, .Term, .Term, .Term, .Term, .Term, .Term])
    regs :=
      (vec [(some 4#u32), (some 5#u32), (some 6#u32), none]) }

def f0.after3 : FnLift :=
  { f0.after2 with
    blocks :=
      (vec [(SsaBlock.mk 0#u32 (vec [0#u32]) (vec [(.RedsCheck 1#u32)]) (.Jump 2#u32 (vec [0#u32]))),
      (SsaBlock.mk 1#u32 (vec []) (vec [(.Line 6#u32), (.ConstAtom 2#u32 8#u32)]) (.Raise 2#u64 2#u32)),
      (SsaBlock.mk 2#u32 (vec [1#u32]) (vec [(.Line 7#u32), (.CallDirect (vec [3#u32]) 1#u32 (vec [1#u32]) (some
      6#u32))]) (.Return (vec [3#u32]))), (SsaBlock.mk 3#u32 (vec []) (vec [(.Prim (vec [4#u32, 5#u32, 6#u32])
      .GetException (vec []) none)]) (.Jump 4#u32 (vec []))), (SsaBlock.mk 4#u32 (vec []) (vec [(.RecvPeek 7#u32
      8#u32)]) (.Branch 8#u32 7#u32 (vec []) 5#u32 (vec []))), (SsaBlock.mk 5#u32 (vec []) (vec [])
      .Unreachable), (SsaBlock.mk 6#u32 (vec []) (vec []) (.Jump 3#u32 (vec []))), (SsaBlock.mk 7#u32 (vec [])
      (vec [.RecvRemove]) (.Return (vec [7#u32])))])
    val_types :=
      (vec [.Term, .Term, .Term, .Term, .Term, .Term, .Term, .Term, .Bool])
    regs :=
      (vec [(some 7#u32), none, none, none]) }

def f0.after4 : FnLift :=
  { f0.after3 with
    blocks :=
      (vec [(SsaBlock.mk 0#u32 (vec [0#u32]) (vec [(.RedsCheck 1#u32)]) (.Jump 2#u32 (vec [0#u32]))),
      (SsaBlock.mk 1#u32 (vec []) (vec [(.Line 6#u32), (.ConstAtom 2#u32 8#u32)]) (.Raise 2#u64 2#u32)),
      (SsaBlock.mk 2#u32 (vec [1#u32]) (vec [(.Line 7#u32), (.CallDirect (vec [3#u32]) 1#u32 (vec [1#u32]) (some
      6#u32))]) (.Return (vec [3#u32]))), (SsaBlock.mk 3#u32 (vec []) (vec [(.Prim (vec [4#u32, 5#u32, 6#u32])
      .GetException (vec []) none)]) (.Jump 4#u32 (vec []))), (SsaBlock.mk 4#u32 (vec []) (vec [(.RecvPeek 7#u32
      8#u32)]) (.Branch 8#u32 7#u32 (vec []) 5#u32 (vec []))), (SsaBlock.mk 5#u32 (vec []) (vec [(.ConstSmall
      9#u32 10#i64), (.Prim (vec []) .CheckTimeout (vec [9#u32]) none), (.RecvWait (some 9#u32) (some 8#u32))])
      (.Jump 4#u32 (vec []))), (SsaBlock.mk 6#u32 (vec []) (vec []) (.Jump 3#u32 (vec []))), (SsaBlock.mk 7#u32
      (vec []) (vec [.RecvRemove]) (.Return (vec [7#u32]))), (SsaBlock.mk 8#u32 (vec []) (vec [(.Prim (vec [])
      .RecvTimeout (vec []) none), (.ConstAtom 10#u32 2#u32)]) (.Return (vec [10#u32])))])
    val_types :=
      (vec [.Term, .Term, .Term, .Term, .Term, .Term, .Term, .Term, .Bool, .Term, .Term])
    regs :=
      (vec [(some 10#u32), none, none, none]) }

def f1.split : FnLift :=
  { LiftFunction.initialState input info1 labels with
    lit_base :=
      0#u32
    bstart :=
      (vec [24#usize, 27#usize])
    bend :=
      (vec [27#usize, 31#usize])
    label_block :=
      (vec [none_, none_, none_, none_, none_, none_, 0#u32, 1#u32, none_, none_, none_, none_]) }

def f1.layout : FnLift :=
  { f1.split with
    lay :=
      (Layout.mk 3#u32 0#u32 0#u32) }

def f1.effects : FnLift :=
  { f1.layout with
    effs :=
      (vec [(Eff.mk (vec []) (vec []) (vec []) false false 0#u32 (vec []) false none false false none none),
      (Eff.mk (vec []) (vec []) (vec []) false false 0#u32 (vec []) false none false false none none), (Eff.mk
      (vec []) (vec []) (vec []) false false 0#u32 (vec []) false none false true none none), (Eff.mk (vec [])
      (vec []) (vec []) false false 0#u32 (vec []) false none false false none none), (Eff.mk (vec [0#u32]) (vec
      []) (vec []) false false 0#u32 (vec [6#u32]) false none false false none none), (Eff.mk (vec []) (vec
      [0#u32]) (vec []) false false 0#u32 (vec []) false none false false none none), (Eff.mk (vec [0#u32]) (vec
      []) (vec []) false false 0#u32 (vec []) false none false true none none)]) }

def f1.pruned : FnLift := f1.effects

def f1.handled : FnLift :=
  { f1.pruned with
    entry_state :=
      (vec [(some (vec [])), (some (vec []))]) }

def f1.ready : FnLift :=
  { f1.handled with
    live :=
      (vec [0#u64, 1#u64]) }

def f1.scheduled : FnLift :=
  { f1.ready with
    blocks :=
      (vec [(SsaBlock.mk 0#u32 (vec [0#u32]) (vec [(.RedsCheck 1#u32)]) (.Jump 2#u32 (vec [0#u32]))),
      (SsaBlock.mk 1#u32 (vec []) (vec []) .Unreachable), (SsaBlock.mk 2#u32 (vec [1#u32]) (vec [])
      .Unreachable)])
    val_types :=
      (vec [.Term, .Term])
    ssa_of :=
      (vec [1#u32, 2#u32])
    param_regs :=
      (vec [(vec []), (vec [0#u32])])
    regs :=
      (vec [(some 0#u32), none, none]) }

def f1.after0 : FnLift :=
  { f1.scheduled with
    blocks :=
      (vec [(SsaBlock.mk 0#u32 (vec [0#u32]) (vec [(.RedsCheck 1#u32)]) (.Jump 2#u32 (vec [0#u32]))),
      (SsaBlock.mk 1#u32 (vec []) (vec [(.Line 11#u32), (.ConstAtom 2#u32 8#u32)]) (.Raise 2#u64 2#u32)),
      (SsaBlock.mk 2#u32 (vec [1#u32]) (vec []) .Unreachable)])
    val_types :=
      (vec [.Term, .Term, .Term])
    regs :=
      (vec [none, none, none]) }

def f1.after1 : FnLift :=
  { f1.after0 with
    blocks :=
      (vec [(SsaBlock.mk 0#u32 (vec [0#u32]) (vec [(.RedsCheck 1#u32)]) (.Jump 2#u32 (vec [0#u32]))),
      (SsaBlock.mk 1#u32 (vec []) (vec [(.Line 11#u32), (.ConstAtom 2#u32 8#u32)]) (.Raise 2#u64 2#u32)),
      (SsaBlock.mk 2#u32 (vec [1#u32]) (vec [(.ConstAtom 3#u32 34#u32), (.Prim (vec [4#u32]) (.Cmp .EqExact)
      (vec [1#u32, 3#u32]) none)]) (.Branch 4#u32 3#u32 (vec []) 1#u32 (vec []))), (SsaBlock.mk 3#u32 (vec [])
      (vec [(.ConstAtom 5#u32 2#u32)]) (.Return (vec [5#u32])))])
    val_types :=
      (vec [.Term, .Term, .Term, .Term, .Bool, .Term])
    regs :=
      (vec [(some 5#u32), none, none]) }

def f2.split : FnLift :=
  { LiftFunction.initialState input info2 labels with
    lit_base :=
      0#u32
    bstart :=
      (vec [31#usize, 34#usize])
    bend :=
      (vec [34#usize, 37#usize])
    label_block :=
      (vec [none_, none_, none_, none_, none_, none_, none_, none_, 0#u32, 1#u32, none_, none_]) }

def f2.layout : FnLift :=
  { f2.split with
    lay :=
      (Layout.mk 3#u32 0#u32 0#u32) }

def f2.effects : FnLift :=
  { f2.layout with
    effs :=
      (vec [(Eff.mk (vec []) (vec []) (vec []) false false 0#u32 (vec []) false none false false none none),
      (Eff.mk (vec []) (vec []) (vec []) false false 0#u32 (vec []) false none false false none none), (Eff.mk
      (vec []) (vec []) (vec []) false false 0#u32 (vec []) false none false true none none), (Eff.mk (vec [])
      (vec []) (vec []) false false 0#u32 (vec []) false none false false none none), (Eff.mk (vec []) (vec
      [0#u32]) (vec []) false false 0#u32 (vec []) false none false false none none), (Eff.mk (vec [0#u32]) (vec
      []) (vec []) false false 0#u32 (vec []) false none false true none none)]) }

def f2.pruned : FnLift := f2.effects

def f2.handled : FnLift :=
  { f2.pruned with
    entry_state :=
      (vec [(some (vec [])), (some (vec []))]) }

def f2.ready : FnLift :=
  { f2.handled with
    live :=
      (vec [0#u64, 0#u64]) }

def f2.scheduled : FnLift :=
  { f2.ready with
    blocks :=
      (vec [(SsaBlock.mk 0#u32 (vec []) (vec [(.RedsCheck 1#u32)]) (.Jump 2#u32 (vec []))), (SsaBlock.mk 1#u32
      (vec []) (vec []) .Unreachable), (SsaBlock.mk 2#u32 (vec []) (vec []) .Unreachable)])
    ssa_of :=
      (vec [1#u32, 2#u32])
    param_regs :=
      (vec [(vec []), (vec [])])
    regs :=
      (vec [none, none, none]) }

def f2.after0 : FnLift :=
  { f2.scheduled with
    blocks :=
      (vec [(SsaBlock.mk 0#u32 (vec []) (vec [(.RedsCheck 1#u32)]) (.Jump 2#u32 (vec []))), (SsaBlock.mk 1#u32
      (vec []) (vec [(.ConstAtom 0#u32 8#u32)]) (.Raise 2#u64 0#u32)), (SsaBlock.mk 2#u32 (vec []) (vec [])
      .Unreachable)])
    val_types :=
      (vec [.Term]) }

def f2.after1 : FnLift :=
  { f2.after0 with
    blocks :=
      (vec [(SsaBlock.mk 0#u32 (vec []) (vec [(.RedsCheck 1#u32)]) (.Jump 2#u32 (vec []))), (SsaBlock.mk 1#u32
      (vec []) (vec [(.ConstAtom 0#u32 8#u32)]) (.Raise 2#u64 0#u32)), (SsaBlock.mk 2#u32 (vec []) (vec
      [(.ConstAtom 1#u32 31#u32)]) (.TailCallBif 25#u32 36#u32 (vec [1#u32])))])
    val_types :=
      (vec [.Term, .Term])
    regs :=
      (vec [(some 1#u32), none, none]) }

def f3.split : FnLift :=
  { LiftFunction.initialState input info3 labels with
    lit_base :=
      0#u32
    bstart :=
      (vec [37#usize, 40#usize])
    bend :=
      (vec [40#usize, 44#usize])
    label_block :=
      (vec [none_, none_, none_, none_, none_, none_, none_, none_, none_, none_, 0#u32, 1#u32]) }

def f3.layout : FnLift :=
  { f3.split with
    lay :=
      (Layout.mk 3#u32 0#u32 0#u32) }

def f3.effects : FnLift :=
  { f3.layout with
    effs :=
      (vec [(Eff.mk (vec []) (vec []) (vec []) false false 0#u32 (vec []) false none false false none none),
      (Eff.mk (vec []) (vec []) (vec []) false false 0#u32 (vec []) false none false false none none), (Eff.mk
      (vec []) (vec []) (vec []) false false 0#u32 (vec []) false none false true none none), (Eff.mk (vec [])
      (vec []) (vec []) false false 0#u32 (vec []) false none false false none none), (Eff.mk (vec [0#u32]) (vec
      [1#u32]) (vec []) false false 0#u32 (vec []) false none false false none none), (Eff.mk (vec []) (vec
      [0#u32]) (vec []) false false 0#u32 (vec []) false none false false none none), (Eff.mk (vec [0#u32,
      1#u32]) (vec []) (vec []) false false 0#u32 (vec []) false none false true none none)]) }

def f3.pruned : FnLift := f3.effects

def f3.handled : FnLift :=
  { f3.pruned with
    entry_state :=
      (vec [(some (vec [])), (some (vec []))]) }

def f3.ready : FnLift :=
  { f3.handled with
    live :=
      (vec [0#u64, 1#u64]) }

def f3.scheduled : FnLift :=
  { f3.ready with
    blocks :=
      (vec [(SsaBlock.mk 0#u32 (vec [0#u32]) (vec [(.RedsCheck 1#u32)]) (.Jump 2#u32 (vec [0#u32]))),
      (SsaBlock.mk 1#u32 (vec []) (vec []) .Unreachable), (SsaBlock.mk 2#u32 (vec [1#u32]) (vec [])
      .Unreachable)])
    val_types :=
      (vec [.Term, .Term])
    ssa_of :=
      (vec [1#u32, 2#u32])
    param_regs :=
      (vec [(vec []), (vec [0#u32])])
    regs :=
      (vec [(some 0#u32), none, none]) }

def f3.after0 : FnLift :=
  { f3.scheduled with
    blocks :=
      (vec [(SsaBlock.mk 0#u32 (vec [0#u32]) (vec [(.RedsCheck 1#u32)]) (.Jump 2#u32 (vec [0#u32]))),
      (SsaBlock.mk 1#u32 (vec []) (vec [(.ConstAtom 2#u32 8#u32)]) (.Raise 2#u64 2#u32)), (SsaBlock.mk 2#u32
      (vec [1#u32]) (vec []) .Unreachable)])
    val_types :=
      (vec [.Term, .Term, .Term])
    regs :=
      (vec [none, none, none]) }

def f3.after1 : FnLift :=
  { f3.after0 with
    blocks :=
      (vec [(SsaBlock.mk 0#u32 (vec [0#u32]) (vec [(.RedsCheck 1#u32)]) (.Jump 2#u32 (vec [0#u32]))),
      (SsaBlock.mk 1#u32 (vec []) (vec [(.ConstAtom 2#u32 8#u32)]) (.Raise 2#u64 2#u32)), (SsaBlock.mk 2#u32
      (vec [1#u32]) (vec [(.ConstAtom 3#u32 31#u32)]) (.TailCallBif 25#u32 36#u32 (vec [3#u32, 1#u32])))])
    val_types :=
      (vec [.Term, .Term, .Term, .Term])
    regs :=
      (vec [(some 3#u32), (some 1#u32), none]) }

end BeamcProofs.Top.Rt.States
