import BeamcProofs.RouteB.Checker.CutGuardOf
import BeamcProofs.RouteB.E2.ApplyMfaRun

/-!
# GUARD-MID, the `ApplyMfa` resolver's window (P4; statements, proofs 12-24 18:00 UTC)

After the packed resolver's row (`CallFunc THUNK_APPLY_MFA_PACKED`, `RowSem.applyMfa`, builtin
branch: `beamc_xret` in the return register, the result in `x_regs[0]`, `applyMfa_builtin_ret`), the
machine runs three more ops before the walk's next boundary (MACRO-FACTS `Resolved`):
* non-tail (`resolver_call_at`): `CmpRI cret, 0; Jcc Eq prop; CallInd cret`, the `CallInd` going to
  `beamc_xret` (`xret_tail`), the boundary after it;
* tail (`tail_mfa_at`): `CmpRI cret, 0; Jcc Eq prop; FrameExit; TailJmpInd cret`, the boundary at
  the `TailJmpInd`.
In between the walk already holds the result in the return register while the machine holds
`beamc_xret` there, so `InvBody` is false and the states' `OpFacts` (CUT-P-GUARD's per-state facts)
come from the resolver's state and the row instead: none of these ops is a runtime call (`site`,
`pre` hold vacuously), none is stopped (`landing`), none stores (`writes`: `LocalWritesKeep`; the
`CallInd`'s return-address word below SP is the resolver state's, `raPush` below the entry slot),
and the pending frames are the resolver state's (`frames`: the row and the three ops keep the
words at and above the entry slot, `FrameChain.keep`).

Named premises (the row's, at the resolver state): `rowMem` (the row's edge keeps the words at and
above the activation's entry slot), and the resolver state's own `OpFacts` (a walk boundary: from
`InvBody`, K2).
-/

namespace BeamcProofs.RouteB.Checker.MidStateResolver

open Aeneas Aeneas.Std beamc_core
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.RouteB.Checker.CutGuardOf
open BeamcProofs.RouteB.Checker.FrameChain

variable {World : Type} {abi : MachEv.Abi} {prog : Prog} {tbl : AbiTable World}
  {runtime : Runtime World}

/-- The row's edge keeps the words at and above `a` (the activation's entry slot) and the stack
bounds. -/
def RowKeepsAbove (a : Nat) (s s' : MachEv.State World) : Prop :=
  s'.stackTop = s.stackTop ∧ s'.stackLo = s.stackLo ∧ s'.frames = s.frames ∧
    ∀ p : BitVec 64, a ≤ p.toNat → p.toNat + 8 ≤ s.stackTop.toNat →
      s'.m.mem.read64 p = s.m.mem.read64 p

/-- **The non-tail window**: `s0` at the resolver, `s1` / `s2` / `s3` at its `CmpRI` / `Jcc` /
`CallInd`, the resolver having returned `beamc_xret`. Each of `s1`, `s2`, `s3` meets `OpFacts`. -/
theorem opFacts_window {s0 s1 s2 s3 : MachEv.State World} {tr0 tr1 tr2 : Trace}
    {c : Std.U8} {l n : Std.U32}
    (h0 : OpFacts abi prog tbl s0)
    (hcallee : tbl.calleeAt prog s0.func s0.m.pc = some (.thunk .applyMfaPacked))
    (e0 : MachEvStep Arch.x86 abi prog tbl runtime s0 tr0 s1)
    (hcmp : prog.opAt s1.func s1.m.pc = some (.CmpRI c 0#i32))
    (hjcc : prog.opAt s1.func (s1.m.pc + 1) = some (.Jcc .Eq l))
    (hind : prog.opAt s1.func (s1.m.pc + 2) = some (.CallInd c n))
    (hx : s1.m.regs c.val = prog.xret) (hxne : prog.xret ≠ 0) (hnone : prog.funcAt prog.xret = none)
    (e1 : MachEvStep Arch.x86 abi prog tbl runtime s1 tr1 s2)
    (e2 : MachEvStep Arch.x86 abi prog tbl runtime s2 tr2 s3)
    (rowMem : ∀ a, (s0.m.regs Arch.x86.spReg).toNat + prog.frameSize s0.func = a →
      RowKeepsAbove a s0 s1) :
    OpFacts abi prog tbl s1 ∧ OpFacts abi prog tbl s2 ∧ OpFacts abi prog tbl s3 := by
  sorry

/-- **The tail window**: `s0` at the resolver, `s1` / `s2` / `s3` at its `CmpRI` / `Jcc` /
`FrameExit` (`tail_mfa_at`), the resolver having returned `beamc_xret`. Each of `s1`, `s2`, `s3`
meets `OpFacts`; the `TailJmpInd` state after them is a walk boundary. -/
theorem opFacts_tailWindow {s0 s1 s2 s3 : MachEv.State World} {tr0 tr1 tr2 : Trace}
    {c : Std.U8} {l n : Std.U32}
    (h0 : OpFacts abi prog tbl s0)
    (hcallee : tbl.calleeAt prog s0.func s0.m.pc = some (.thunk .applyMfaPacked))
    (e0 : MachEvStep Arch.x86 abi prog tbl runtime s0 tr0 s1)
    (hcmp : prog.opAt s1.func s1.m.pc = some (.CmpRI c 0#i32))
    (hjcc : prog.opAt s1.func (s1.m.pc + 1) = some (.Jcc .Eq l))
    (hexit : prog.opAt s1.func (s1.m.pc + 2) = some (.FrameExit n))
    (htail : prog.opAt s1.func (s1.m.pc + 3) = some (.TailJmpInd c))
    (hx : s1.m.regs c.val = prog.xret) (hxne : prog.xret ≠ 0)
    (e1 : MachEvStep Arch.x86 abi prog tbl runtime s1 tr1 s2)
    (e2 : MachEvStep Arch.x86 abi prog tbl runtime s2 tr2 s3)
    (rowMem : ∀ a, (s0.m.regs Arch.x86.spReg).toNat + prog.frameSize s0.func = a →
      RowKeepsAbove a s0 s1) :
    OpFacts abi prog tbl s1 ∧ OpFacts abi prog tbl s2 ∧ OpFacts abi prog tbl s3 := by
  sorry

end BeamcProofs.RouteB.Checker.MidStateResolver
