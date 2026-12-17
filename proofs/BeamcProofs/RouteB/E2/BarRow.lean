import BeamcProofs.Sim.F0.FinishMach
import BeamcProofs.RouteB.E2.BifRowOut

/-!
# `BAR-ROW`: the machine step at a direct-BIF barrier satisfies its row (V2, lead 12-16 10:14)

At a `CallFunc g` whose callee is the direct-BIF thunk (`thunkOf g = some .bifDirect`), every
`MachEv` step of the concrete table (`MachEv.abiTable`) is the runtime call: it satisfies
`CallSiteOk` and `RowSat` of the thunk's row, and that row's semantics is `.bifDirect`
(R-RT-CallBifDirect). The step part is `F0.step_call'`; the row is the table's (`rfl`).
LV's `u1raised` layer uses it for the target side of a `Barrier` step; the producer side (the
barrier's `[m, f]`, args and roots) is V1b's `one_op_callBifDirect` (`RouteB/E2/Barrier.lean`).

`BAR-ROW-MFA` (`TAILMFA-U1`, P3, lead 12-16 23:15) is the same for the packed-MFA thunk
(`.applyMfaPacked`) on its builtin branch: given the resolver's `unpack` of the packed MFA and that
it names an F0 builtin (both premises, P1 12-16 22:22; the builtin link `has_key ps.bifs ⇒
F0Builtin` is its own `TAILMFA-U1` cell), the step is the BIF call on the `ctx` x registers, the
result in `x0`, `retReg = xret` on return and `retReg = 0 ∧ ExcOf` on raise. Both rows give the
one shape `BifRowOut` that P1's row-parameterised `U1Raised` consumes.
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

/-- The direct-BIF row's semantics in the shared shape. -/
theorem bifRowOut_bifDirect {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {s s' : State W} {tr : Trace} {w₁ : W}
    (h : RowSem.holds arch abi prog runtime .bifDirect s tr w₁ s') :
    ∃ m f n, prog.bifOfKey (arch.arg s.m 1).toNat = some (m, f, n) ∧ 2 + n ≤ arch.cArgs.length ∧
      F0Builtin (prog.atomName m) (prog.atomName f) n ∧
      BifRowOut arch abi prog runtime s tr w₁ s' m f
        ((List.range n).map (fun i => arch.arg s.m (2 + i))) (s'.m.regs arch.retReg) theNonValue := by
  obtain ⟨m, f, n, vals, outcome, key, len, bi, args, step, res⟩ := h
  refine ⟨m, f, n, key, len, bi, ⟨vals, outcome, args, step, ?_, ?_⟩⟩
  · rintro v rfl
    exact ⟨res, fun hn => FullRepr.not_theNonValue (hn ▸ res)⟩
  · rintro e rfl
    exact res

/-- The packed-MFA row's semantics on its builtin branch, in the shared shape; besides, a nonzero
`retReg` is `xret` (the return case: `BifRowOut` only says `≠ 0`). -/
theorem bifRowOut_applyMfa {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {s s' : State W} {tr : Trace} {w₁ : W} {m f n : Nat}
    (hun : unpack (arch.arg s.m 1) = some (m, f, n))
    (hb : F0Builtin (prog.atomName m) (prog.atomName f) n)
    (xretNe : prog.xret ≠ 0)
    (h : RowSem.holds arch abi prog runtime (.applyMfa unpack exportOf) s tr w₁ s') :
    n ≤ abi.xRegs ∧
      BifRowOut arch abi prog runtime s tr w₁ s' m f
        ((List.range n).map (fun i => ctxWord abi s (.xReg i))) (ctxWord abi s' (.xReg 0)) 0 ∧
      (s'.m.regs arch.retReg ≠ 0 → s'.m.regs arch.retReg = prog.xret) := by
  obtain ⟨m', f', n', hu, len, br⟩ := h
  rw [hun] at hu
  obtain ⟨rfl, rfl, rfl⟩ : m = m' ∧ f = f' ∧ n = n' := by simpa using hu
  simp only [hb, ite_true] at br
  obtain ⟨vals, outcome, args, step, res⟩ := br
  refine ⟨len, ⟨vals, outcome, args, step, ?_, ?_⟩, ?_⟩
  · rintro v rfl
    exact ⟨res.2, res.1 ▸ xretNe⟩
  · rintro e rfl
    exact res
  · intro hne
    cases outcome with
    | returned v => exact res.1
    | raised e => exact absurd res.1 hne

/-- **BAR-ROW-MFA.** At a `CallFunc g` whose callee is the packed-MFA thunk, on the builtin branch
(the packed word unpacks to `(m, f, n)` and `F0Builtin m f n`), every `MachEv` step of the concrete
table satisfies `CallSiteOk` and `RowSat` of the thunk's row, and its effect is `BifRowOut` on the
`ctx` x registers (`retReg = xret` on return, `retReg = 0 ∧ ExcOf` on raise); the concrete table
admits no signals, so the world after the step is the BIF's `w₁`. -/
theorem barrier_rowSat_applyMfaPacked {arch : Arch} {abi : Abi} {prog : Prog}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {runtime : Runtime W}
    {s s' : State W} {tr : Trace} {f sp : Std.U32} {m fn n : Nat}
    (hop : prog.opAt s.func s.m.pc = some (.CallFunc f sp))
    (hk : thunkOf f.val = some .applyMfaPacked)
    (hun : unpack (arch.arg s.m 1) = some (m, fn, n))
    (hb : F0Builtin (prog.atomName m) (prog.atomName fn) n)
    (xretNe : prog.xret ≠ 0)
    (e : MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime s tr s') :
    ((abiTable (W := W) arch thunkOf unpack exportOf).row (.thunk .applyMfaPacked)).sem =
        .applyMfa unpack exportOf ∧
      CallSiteOk arch abi prog ((abiTable (W := W) arch thunkOf unpack exportOf).row
        (.thunk .applyMfaPacked)) (.thunk .applyMfaPacked) s ∧
      RowSat arch abi prog runtime (abiTable (W := W) arch thunkOf unpack exportOf).signals
        ((abiTable (W := W) arch thunkOf unpack exportOf).row (.thunk .applyMfaPacked)) s tr s' ∧
      n ≤ abi.xRegs ∧
      ∃ w₁, BifRowOut arch abi prog runtime s tr w₁ s' m fn
          ((List.range n).map (fun i => ctxWord abi s (.xReg i))) (ctxWord abi s' (.xReg 0)) 0 ∧
        (s'.m.regs arch.retReg ≠ 0 → s'.m.regs arch.retReg = prog.xret) ∧
        s'.proc.world = w₁ := by
  have hc : (abiTable (W := W) arch thunkOf unpack exportOf).calleeAt prog s.func s.m.pc =
      some (.thunk .applyMfaPacked) := by
    unfold AbiTable.calleeAt
    rw [hop]
    simp [abiTable, hk]
  obtain ⟨site, sat⟩ := BeamcProofs.Sim.F0.step_call' hc e
  have sat' := sat
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, holds, signal, -⟩ := sat'
  obtain ⟨-, -, ⟨-, -, hw⟩, -⟩ := signal
  obtain ⟨len, out, ret⟩ := bifRowOut_applyMfa hun hb xretNe holds
  exact ⟨rfl, site, sat, len, w₁, out, ret, hw⟩

end BeamcProofs.RouteB.E2
