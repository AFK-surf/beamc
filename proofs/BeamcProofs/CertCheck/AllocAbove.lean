import BeamcProofs.CertCheck.Region

/-!
# `AllocAbove`: the epoch's allocation zone lies above the young generation's start

The walk invariant's clause for `YOUNG-BELOW-HEAP0` (a leaf: only `Region`, so `CutInv` /
`CutInvStep` can import it). While the epoch has an allocation base (`heap0` set, `room > 0`),
every range of the epoch's allocation zone `Zn.alloc` starts at or above `y`, the machine's
`proc.youngLo.toNat`. With `RegionFacts.alloc` (the region `[ρ heap0, ρ heap0 + room)` lies in
`Zn.alloc`) it bounds the allocation base (`youngBelow_of_region`).
-/

namespace BeamcProofs.CertCheck.YoungBelowHeap0

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Region

/-- **The epoch's allocation zone lies at or above `y`** (the machine's `proc.youngLo.toNat`) and
ends below 2^64 (the machine's ends at the heap limit) while the epoch has an allocation base. -/
def AllocAbove (Zn : Zones) (y : Nat) (st : certcheck_mach.MState) : Prop :=
  st.heap0 ≠ ssa_sym.sym.NONE → st.room > 0#i64 → ∀ a w, Zn.alloc a w → y ≤ a ∧ a + w < 2 ^ 64

theorem sat_val (x y : I64) :
    (core.num.I64.saturating_add x y).val =
      max (-9223372036854775808) (min 9223372036854775807 (x.val + y.val)) := by
  have e : (core.num.I64.saturating_add x y) =
      ⟨BitVec.ofInt 64 (max (IScalar.min .I64) (min (IScalar.max .I64) (x.val + y.val)))⟩ := rfl
  rw [e, IScalar.min_I64_eq, IScalar.max_I64_eq]
  show (BitVec.ofInt 64 _).toInt = _
  rw [BitVec.toInt_ofInt]
  simp only [Int.bmod]
  split <;> omega

/-- The first word of the region (`k = 0`, width 1) is a `HeapWord` while `room > 0`. -/
theorem heapWord_base {st : certcheck_mach.MState} (hr : st.room > 0#i64) :
    HeapWord st.heap0 0#i64 1#u8 st := by
  refine ⟨rfl, hr, le_refl _, ?_⟩
  have hr' : (0 : Int) < st.room.val := by
    have : (0#i64 : I64).val < st.room.val := hr
    simpa using this
  have hw : (UScalar.hcast .I64 (1#u8 : U8)).val = (1 : Int) := by
    rw [UScalar.hcast_val_eq]; rfl
  show (core.num.I64.saturating_add 0#i64 (UScalar.hcast .I64 (1#u8 : U8))).val ≤ st.room.val
  rw [sat_val, hw]
  have : (0#i64 : I64).val = 0 := rfl
  rw [this]
  omega

/-- **`YOUNG-BELOW-HEAP0` from the region facts**: the allocation base's word is at or above `y`. -/
theorem youngBelow_of_region {Zn : Zones} {E : BeamcProofs.SsaSym.W.WEnv} {ρ : Nat → BitVec 64}
    {st : certcheck_mach.MState} {y : Nat} (hR : RegionFacts Zn E ρ st) (hA : AllocAbove Zn y st)
    (h0 : st.heap0 ≠ ssa_sym.sym.NONE) (hr : st.room > 0#i64) :
    y ≤ (ρ st.heap0.val).toNat := by
  obtain ⟨-, z⟩ := hR.alloc st.heap0 0#i64 1#u8 (by decide) (heapWord_base hr)
  have h := (hA h0 hr _ _ z).1
  have e : ρ st.heap0.val + I64.bv 0#i64 = ρ st.heap0.val := by
    have z0 : I64.bv 0#i64 = 0#64 := rfl
    simp only [z0, BitVec.add_zero]
  rw [e] at h
  exact h

/-- An epoch without an allocation base (the walk's start, after a barrier's `new_epoch`). -/
theorem allocAbove_noHeap0 (Zn : Zones) (y : Nat) {st : certcheck_mach.MState}
    (h : st.heap0 = ssa_sym.sym.NONE) : AllocAbove Zn y st :=
  fun h0 => absurd h h0

/-- A step that keeps the zones, the allocation base, the room and `youngLo` keeps `AllocAbove`. -/
theorem allocAbove_keep {Zn : Zones} {y : Nat} {st st' : certcheck_mach.MState}
    (h : AllocAbove Zn y st) (e0 : st'.heap0 = st.heap0) (er : st'.room = st.room) :
    AllocAbove Zn y st' := by
  intro h0 hr
  rw [e0] at h0; rw [er] at hr
  exact h h0 hr

/-- `RegionSame` keeps `AllocAbove` (the `Coh.Step` of `rebuild`, `reg_get`). -/
theorem allocAbove_regionSame {Zn : Zones} {y : Nat} {st st' : certcheck_mach.MState}
    (h : AllocAbove Zn y st) (hs : RegionSame st st') : AllocAbove Zn y st' :=
  allocAbove_keep h hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1

end BeamcProofs.CertCheck.YoungBelowHeap0
