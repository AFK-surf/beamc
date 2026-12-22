import BeamcProofs.RouteB.Checker.MachSim
import BeamcProofs.Sim.MachEvFrameChain
import BeamcProofs.Sim.F0.NarrowLC

/-!
# The guard a CUT run can meet (K2, CUT-P-GUARD)

`CutCompose.GuardOb` asks `MachEv.Guard` of every related state reachable from any `s0`. Three
things are wrong with it for the cut route:

* it is weaker than what the first hop reads (`GuardLC`: `LandingVal`, `ChainHere`, `PreHere`,
  `InMem` besides);
* it does not know that `s0` is a boot state, without which `InMem` does not follow
  (`reach_inMem` starts from `Init`);
* it is too strong in one clause: `Guard`'s `NoIndirect` says a running state is at no `CallInd`
  (the narrow build), and the cut checker accepts one, the T8 call's `CallInd cret`
  (E2-APPLYMFA-RESTATE). `NoIndirect` is false there.

`GuardCut` is `GuardLC` with `NoIndirect` cut down to `NoDense`, the clause that rules out a dense
jump table. The first hop reads `NoIndirect` at two edges only (`Top/NativeDispatchX86.lean`):
`jumpTable`, which `NoDense` still refutes, and `callXret`, whose native plan is on main
(`callXretGen_plan`) and is to be wired in there (CUT-CALLXRET-PLAN, open, owner V1b).
-/

namespace BeamcProofs.RouteB.Checker.CutGuard

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top
open BeamcProofs.RouteB.Checker

variable {World : Type}

/-- **No dense jump-table dispatch** at a running state (`NoIndirect`'s last clause). -/
def NoDense (prog : Prog) (s : MachEv.State World) : Prop :=
  s.outcome = .running → ∀ r, prog.opAt s.func s.m.pc = some (.TailJmpInd r) →
    prog.denseAt s.func s.m.pc = none

/-- **The guard on a CUT run's related states.** -/
structure GuardCut (arch : Arch) (abi : MachEv.Abi) (prog : Prog) (tbl : AbiTable World)
    (rows : Nat → Option (Nat × List FLoc)) (s : MachEv.State World) : Prop where
  site : ∀ c, tbl.calleeAt prog s.func s.m.pc = some c → CallSiteOk arch abi prog (tbl.row c) c s
  store : StoreKept abi prog s
  ret : RetKept arch prog s
  step : CanStep arch abi prog tbl s
  dense : NoDense prog s
  landing : LandingVal arch abi prog s
  chain : ChainHere arch prog tbl rows s
  pre : PreHere arch abi prog tbl s
  mem : InMem abi prog s

/-- The narrow build's guard gives it. -/
theorem GuardCut.of_guardLC {arch : Arch} {abi : MachEv.Abi} {prog : Prog} {tbl : AbiTable World}
    {rows : Nat → Option (Nat × List FLoc)} {s : MachEv.State World}
    (h : GuardLC arch abi prog tbl rows s) : GuardCut arch abi prog tbl rows s := by
  obtain ⟨⟨⟨site, store, ret, step, ind⟩, landing⟩, chain, pre, mem⟩ := h
  exact ⟨site, store, ret, step, fun run => (ind run).2.2, landing, chain, pre, mem⟩

/-- At a `CallInd` the narrow guard fails: `CutCompose.GuardOb` has no proof for a function with a T8 call. -/
theorem not_guard_of_callInd {arch : Arch} {abi : MachEv.Abi} {prog : Prog} {tbl : AbiTable World}
    {s : MachEv.State World} {r : Aeneas.Std.U8} {n : Aeneas.Std.U32} (run : s.outcome = .running)
    (hop : prog.opAt s.func s.m.pc = some (.CallInd r n)) : ¬ MachEv.Guard arch abi prog tbl s :=
  fun h => (h.2.2.2.2 run).1 r n hop

variable {arch : Arch} {abi : MachEv.Abi} {prog : Prog} {tbl : AbiTable World}
  {rows : Nat → Option (Nat × List FLoc)} {runtime : Runtime World}

/-- **The guard along the runs from a boot state** (V5's form (d), with LV and G7, 12-22): every
machine state reachable from `s0` meets `GuardCut`. No relation is named: the facts come run by
run, and G7's `machSimAtBoot_of_runs` takes any guard predicate. It is to be proved for a boot state
whose source run is safe (`SafeFrom`); an unsafe source does not give it (V5). -/
def GuardRuns (arch : Arch) (abi : MachEv.Abi) (prog : Prog) (tbl : AbiTable World)
    (rows : Nat → Option (Nat × List FLoc)) (runtime : Runtime World) (s0 : MachEv.State World) :
    Prop :=
  ∀ t, ReachFromM arch abi prog tbl runtime s0 t → GuardCut arch abi prog tbl rows t

/-- **`InMem` along the runs from a boot state**, when every state on them writes only words that
may be written (`StepWritesKeep`, given that state's separations). -/
theorem inMem_of_runs {s0 : MachEv.State World}
    (w : ∀ u, ReachFromM arch abi prog tbl runtime s0 u → OffSeparated abi prog u →
      BinsSeparated abi u → XExtraSep abi prog u → StepWritesKeep arch abi prog u)
    {f : Nat} (init : MachEv.Init arch abi prog f s0) {t : MachEv.State World}
    (reach : ReachFromM arch abi prog tbl runtime s0 t) : InMem abi prog t := by
  obtain ⟨k, tr, seg⟩ := reach
  exact Sim.F0.Narrow.reach_inMem init seg fun u k' tr' path => w u ⟨k', tr', path⟩

end BeamcProofs.RouteB.Checker.CutGuard
