import BeamcProofs.CertCheck.Walk
import BeamcProofs.CertCheck.ZonesIn

/-!
# Dropping the walk's allocation zone (K2 with LV / V2, 12-22)

An epoch without room has no allocated word, so the walk may drop its allocation zone right after a
`B_BIFCMP` barrier (`new_epoch` sets `room = 0`). The zones' tie to the machine (`ZonesIn`, owner V2)
then asks nothing of the heap limit across the comparison: no fact about the runtime row is needed.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.ZonesDrop

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Region
open BeamcProofs.CertCheck.Walk (CohAtP)

/-- The zones with no allocation area. -/
def dropAlloc (Zn : Zones) : Zones :=
  { Zn with
    alloc := fun _ _ => False
    stack_alloc := fun _ _ _ _ _ h => h.elim
    ctx_alloc := fun _ _ _ _ _ h => h.elim
    alloc_heap := fun _ _ _ _ h => h.elim
    alloc_cursor := fun _ _ _ _ h => h.elim }

/-- **An epoch without room needs no allocation zone**: `new_epoch` sets `room = 0`, so right after
a `B_BIFCMP` barrier the walk may drop the allocation zone. -/
theorem regionFacts_dropAlloc {Zn : Zones} {E : WEnv} {ρ : Nat → BitVec 64}
    {st : certcheck_mach.MState} (hr : ¬ st.room > 0#i64) (rf : RegionFacts Zn E ρ st) :
    RegionFacts (dropAlloc Zn) E ρ st :=
  ⟨rf.stack, rf.ctx, fun _ _ _ _ h => absurd h.2.1 hr, rf.term, rf.cursor⟩

/-- **`CohAtP` with the allocation zone dropped**, at a state without room (LV's composition of the
`B_BIFCMP` event, after P1's `cohAtP_bifcmp`). -/
theorem cohAtP_dropAlloc {P : WEnv → Prop} {Zn : Zones} {R : Reads}
    {hv : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    {a : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState} (hr : ¬ a.2.room > 0#i64)
    (c : CohAtP P Zn R hv cm ma vn pin lits a) :
    CohAtP P (dropAlloc Zn) R hv cm ma vn pin lits a := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, rest⟩ := c
  exact ⟨ba, bm, rb, lb, E, ρ, φ, { hc with region := regionFacts_dropAlloc hr hc.region }, rest⟩

section
open BeamcProofs.CertCheck.Region
open BeamcProofs.CertCheck.ZonesIn (ZonesIn)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

/-- **`ZonesIn` with the allocation zone dropped**, across a step that keeps the stack bounds and the
`ctx` address: of the heap limit only `youngLo ≤ heap_limit` after the step is asked. -/
theorem zonesIn_dropAlloc {W : Type} {abi : MachEv.Abi} {s s' : MachEv.State W} {Zn : Zones}
    (h : ZonesIn abi s Zn) (lo : s'.stackLo = s.stackLo) (top : s'.stackTop = s.stackTop)
    (ca : s'.proc.ctxAddr = s.proc.ctxAddr)
    (yl : s'.proc.youngLo.toNat ≤ (ctxWord abi s' .heapLimit).toNat)
    (hcur : ∀ a w, Zn.cursor a w → 0 < w ∧ s'.proc.youngLo.toNat ≤ a ∧
      a + w ≤ (ctxWord abi s' .heapLimit).toNat ∧
      ∀ x, a ≤ x → x < a + w → s'.proc.ctxAddrs x = true) :
    ZonesIn abi s' (dropAlloc Zn) := by
  refine ⟨?_, ?_, ⟨_, le_rfl, yl, fun _ _ hz => hz.elim⟩, hcur⟩
  · show Zn.stack = _
    rw [h.stack]; funext a w; simp only [ZonesOf.stackZ, lo, top]
  · show Zn.ctx = _
    rw [h.ctx]; funext a w; simp only [ZonesOf.ctxZ, ZonesOf.ctxA, ca]

end

end BeamcProofs.CertCheck.ZonesDrop
