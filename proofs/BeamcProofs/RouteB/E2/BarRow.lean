import BeamcProofs.Sim.F0.FinishMach

/-!
# `BAR-ROW`: the machine step at a direct-BIF barrier satisfies its row (V2, lead 12-16 10:14)

At a `CallFunc g` whose callee is the direct-BIF thunk (`thunkOf g = some .bifDirect`), every
`MachEv` step of the concrete table (`MachEv.abiTable`) is the runtime call: it satisfies
`CallSiteOk` and `RowSat` of the thunk's row, and that row's semantics is `.bifDirect`
(R-RT-CallBifDirect). The step part is `F0.step_call'`; the row is the table's (`rfl`).
LV's `u1raised` layer uses it for the target side of a `Barrier` step; the producer side (the
barrier's `[m, f]`, args and roots) is V1b's `one_op_callBifDirect` (`RouteB/E2/Barrier.lean`).
-/

namespace BeamcProofs.RouteB.E2

open Aeneas Aeneas.Std beamc_core BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type}

/-- **BAR-ROW.** -/
theorem barrier_rowSat_bifDirect {arch : Arch} {abi : Abi} {prog : Prog}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {runtime : Runtime W}
    {s s' : State W} {tr : Trace} {f sp : Std.U32}
    (hop : prog.opAt s.func s.m.pc = some (.CallFunc f sp))
    (hk : thunkOf f.val = some .bifDirect)
    (e : MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime s tr s') :
    ((abiTable (W := W) arch thunkOf unpack exportOf).row (.thunk .bifDirect)).sem = .bifDirect ∧
      CallSiteOk arch abi prog ((abiTable (W := W) arch thunkOf unpack exportOf).row (.thunk .bifDirect))
        (.thunk .bifDirect) s ∧
      RowSat arch abi prog runtime (abiTable (W := W) arch thunkOf unpack exportOf).signals
        ((abiTable (W := W) arch thunkOf unpack exportOf).row (.thunk .bifDirect)) s tr s' := by
  have hc : (abiTable (W := W) arch thunkOf unpack exportOf).calleeAt prog s.func s.m.pc =
      some (.thunk .bifDirect) := by
    unfold AbiTable.calleeAt
    rw [hop]
    simp [abiTable, hk]
  obtain ⟨site, sat⟩ := BeamcProofs.Sim.F0.step_call' hc e
  exact ⟨rfl, site, sat⟩

end BeamcProofs.RouteB.E2
