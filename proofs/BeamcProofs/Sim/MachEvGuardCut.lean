import BeamcProofs.Sim.MachEvFrameChain

/-!
# `GuardCut`: the first hop's guard without `NoIndirect` (K2, CUT-P-GUARD)

`GuardLC` with `Guard`'s `NoIndirect` cut down to `NoDense`: the cut checker accepts the T8 call's
`CallInd cret`, at which `NoIndirect` is false (`not_guard_of_callInd`). It sits here, below the
first hop, so that `Top/NativeDispatchX86.lean` can take it (CUT-CALLXRET-PLAN, V1b); the strict
route gives it by `GuardCut.of_guardLC`. `RouteB/Checker/CutGuard.lean` states it along a CUT run.
-/

namespace BeamcProofs.Sim.MachEv

variable {World : Type}

/-- **No dense jump-table dispatch** at a running state (`NoIndirect`'s last clause). -/
def NoDense (prog : Prog) (s : State World) : Prop :=
  s.outcome = .running → ∀ r, prog.opAt s.func s.m.pc = some (.TailJmpInd r) →
    prog.denseAt s.func s.m.pc = none

/-- **The guard on a CUT run's related states.** -/
structure GuardCut (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable World)
    (rows : Nat → Option (Nat × List FLoc)) (s : State World) : Prop where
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
theorem GuardCut.of_guardLC {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable World}
    {rows : Nat → Option (Nat × List FLoc)} {s : State World}
    (h : GuardLC arch abi prog tbl rows s) : GuardCut arch abi prog tbl rows s := by
  obtain ⟨⟨⟨site, store, ret, step, ind⟩, landing⟩, chain, pre, mem⟩ := h
  exact ⟨site, store, ret, step, fun run => (ind run).2.2, landing, chain, pre, mem⟩

/-- At a `CallInd` the narrow guard fails: `CutCompose.GuardOb` has no proof for a function with a T8 call. -/
theorem not_guard_of_callInd {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable World}
    {s : State World} {r : Aeneas.Std.U8} {n : Aeneas.Std.U32} (run : s.outcome = .running)
    (hop : prog.opAt s.func s.m.pc = some (.CallInd r n)) : ¬ Guard arch abi prog tbl s :=
  fun h => (h.2.2.2.2 run).1 r n hop

end BeamcProofs.Sim.MachEv
