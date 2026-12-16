import BeamcProofs.CertCheck.BootMax

/-!
# `inv0` on `max(a, b)` (R10, composed)

P3's boot contract `BootMax.boot_maxW` (cut 0 of `max` on `XmaxW`, the lowered code
`maxCode_lowered`, the source's `maxSafe`) composed with `inv0`: `Inv … 0` on that object
(`inv0_max`), and its conclusion reached on path 0 (`inv0_max_fires`: an accepted path, its arm
trace, its walk state at index 0, and the coherent target valuation with the entry CSRs).
Remaining named premises: `gcG` (V2 `applyGc_grow`), `tgtFacts` (LV `arena_facts_ok_sound`).
Hand-written object: the real-object half is OPEN `CUTWALK-INV0-REAL-WITNESS`.
-/

namespace BeamcProofs.CertCheck.Inv0Max

open Aeneas Aeneas.Std Result BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.BootMax
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **`Inv` at index 0 on `max`.** -/
theorem inv0_max (runtime : Runtime World) (process : Process World)
    (σt : BeamcProofs.Sim.MachEv.State World) (view : BeamcProofs.Sim.HeapView)
    (hf : σt.func = 0) (hpc : σt.m.pc = 0) (π : Nat → Nat) (R : BeamcProofs.SsaSym.W.Reads)
    (gcG : GcGrows)
    (tgtFacts : ∀ pi ci ar0 w0 y psT lits, ci.val = 0 → Accepted (XmaxW runtime) pi ci ar0 w0 →
      TgtAt (XmaxW runtime) pi ci ar0 w0 0 y psT lits → BeamcProofs.CertCheck.Walk.Facts y.1) :
    Inv (XmaxW runtime) (fun k => σt.m.regs k) 0 π 0 (s0 process (argOf σt 0) (argOf σt 1)) σt :=
  inv0 (boot_maxW runtime process σt view hf hpc) R gcG tgtFacts
    (Inv0Witness.srcStartBlock (xmaxW_isMax runtime))

/-- **Its conclusion is reached**: on path 0 of cut 0, an accepted run with an arm trace and a
walk state at index 0, whose target valuation is coherent with `σt` and has the entry CSRs. -/
theorem inv0_max_fires (runtime : Runtime World) (process : Process World)
    (σt : BeamcProofs.Sim.MachEv.State World) (view : BeamcProofs.Sim.HeapView)
    (hf : σt.func = 0) (hpc : σt.m.pc = 0) (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows)
    (tgtFacts : ∀ pi ci ar0 w0 y psT lits, ci.val = 0 → Accepted (XmaxW runtime) pi ci ar0 w0 →
      TgtAt (XmaxW runtime) pi ci ar0 w0 0 y psT lits → BeamcProofs.CertCheck.Walk.Facts y.1) :
    ∃ ar0 tr y psT lits, Accepted (XmaxW runtime) 0#usize 0#usize ar0 0#u64 ∧
      PathTrace (XmaxW runtime) 0#usize 0#usize tr ∧ 0 < tr.length ∧
      TgtAt (XmaxW runtime) 0#usize 0#usize ar0 0#u64 0 y psT lits ∧
      ∃ (Zn : BeamcProofs.CertCheck.Region.Zones) (Ew : BeamcProofs.SsaSym.W.WEnv)
        (ρ : Nat → BitVec 64) (φ : Nat → BeamcProofs.RouteB.Checker.MachInv.FlagState),
        CohAtE Zn (BeamcProofs.SsaSym.W.Reads.ofState σt.m) lits (y.1, y.2.1) Ew ρ φ ∧
        Ew.csr = (fun r => some (σt.m.regs r)) := by
  have hX := xmaxW_isMax (World := World) runtime
  obtain ⟨ar0, hA⟩ := Inv0Witness.accepted hX (pi := 0#usize) (.inl rfl)
  obtain ⟨tr, hT, hlen⟩ := Inv0Witness.pathTrace hX (pi := 0#usize) (.inl rfl)
  obtain ⟨y, psT, lits, ht, hy⟩ := Inv0Witness.tgtAt0 hA
  obtain ⟨Zn, Ew, ρ, φ, hc, hcsr, -⟩ :=
    inv0_max runtime process σt view hf hpc (fun _ => 0) R gcG tgtFacts 0#usize 0#usize ar0 0#u64
      tr (by simp) hA hT hlen (fun j hj => absurd hj (Nat.not_lt_zero _)) y psT lits ht hy
  exact ⟨ar0, tr, y, psT, lits, hA, hT, hlen, ht, Zn, Ew, ρ, φ, hc, hcsr⟩

end BeamcProofs.CertCheck.Inv0Max
