import BeamcProofs.CertCheck.ZonesOf
import BeamcProofs.CertCheck.WalkGcStep

/-!
# The collection's epoch opening: the new allocation region (ZONE-ALLOC, `gc_sound`)

After an accepted `apply_gc` with a heap register and `room > 0`, the checker reads the heap
register (`reg_get`, node `i6`) and sets `heap0 := i6`, `room := room` (E2-ROOM). `HeapPrem` asks
that the new region's words lie in the collection's allocation zone. `heapPrem_set` proves it from
"`[ρ i6, ρ i6 + room)` is in `Zn'.alloc`"; `heapPrem_zonesOf` from the machine's zones after the
collection (`zonesOf` at the opening's heap top `top`), given that the heap register word `hw`
after the collection starts at or above `top` and `hw + room ≤ heap_limit` (T6 / R-RT-GcAlloc:
the collector returns with `heap_top + room ≤ heap_limit`).
-/

namespace BeamcProofs.CertCheck.GcOpening

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Region
open BeamcProofs.CertCheck.WalkGcStep (HeapPrem)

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

theorem hcast_val {ty : UScalarTy} (w : UScalar ty) (h : w.val < 2 ^ 63) :
    (UScalar.hcast .I64 w).val = (w.val : Int) := by
  rw [UScalar.hcast_val_eq]
  have : IScalarTy.I64.numBits = 64 := rfl
  rw [this]; simp only [Int.bmod]
  split <;> omega

/-- A `HeapWord` of the new region as natural numbers: `k + w ≤ room`, `k ≥ 0`. -/
theorem heapWord_nat {k : I64} {w : U8} {room : U32}
    (hk : k >= 0#i64) (hs : core.num.I64.saturating_add k (UScalar.hcast .I64 w) <= UScalar.hcast .I64 room) :
    0 ≤ k.val ∧ k.val + w.val ≤ room.val := by
  have hw : (UScalar.hcast .I64 w).val = (w.val : Int) := hcast_val w (by scalar_tac)
  have hr : (UScalar.hcast .I64 room).val = (room.val : Int) := hcast_val room (by scalar_tac)
  have hk' : 0 ≤ k.val := by
    have : (0#i64 : I64).val ≤ k.val := hk
    simpa using this
  have hs' : (core.num.I64.saturating_add k (UScalar.hcast .I64 w)).val ≤ (UScalar.hcast .I64 room).val := hs
  rw [sat_val, hw, hr] at hs'
  refine ⟨hk', ?_⟩
  have hr32 : (room.val : Int) < 2 ^ 32 := by scalar_tac
  omega

/-- **The new region lies in `Zn'.alloc`** once `[ρ i6, ρ i6 + room)` does. -/
theorem heapPrem_set {Zn' : Zones} {R' : Reads} {arF : Arena} {st4 : certcheck_mach.MState} {i6 : U32}
    {room : U32}
    (alloc : ∀ E ρ φ, Coh Zn' R' arF st4 E ρ φ → (ρ i6.val).toNat + room.val ≤ 2 ^ 64 ∧
      ∀ a w, (ρ i6.val).toNat ≤ a → a + w ≤ (ρ i6.val).toNat + room.val → 0 < w → Zn'.alloc a w) :
    HeapPrem Zn' R' arF st4 { st4 with heap0 := i6, room := UScalar.hcast .I64 room } := by
  intro E ρ φ hc
  have rf := hc.region
  obtain ⟨fit, hz⟩ := alloc E ρ φ hc
  refine ⟨fun k w hw hs => rf.stack k w hw hs, fun k hk => rf.ctx k hk, ?_,
    fun b k w hw ht => rf.term b k w hw ht, rf.no_cursor⟩
  intro b k w hw hH
  obtain ⟨rfl, -, hk, hs⟩ := hH
  obtain ⟨hk0, hkw⟩ := heapWord_nat hk hs
  have hkn : k.bv.toNat = k.val.toNat := by
    have hc := BitVec.toInt_eq_toNat_cond k.bv
    have hkv : k.val = k.bv.toInt := rfl
    have := k.bv.isLt
    split at hc <;> omega
  have hsum : (ρ b.val + k.bv).toNat = (ρ b.val).toNat + k.val.toNat := by
    rw [BitVec.toNat_add, hkn]
    have : (ρ b.val).toNat + k.val.toNat < 2 ^ 64 := by omega
    exact Nat.mod_eq_of_lt this
  rw [hsum]
  refine ⟨by omega, hz _ _ (by omega) (by omega) hw⟩

/-- **The collection's allocation region from the machine's zones.** With the zones after the
collection `zonesOf … s' … top`, the heap register's word `hw` after it (`ρ i6 = hw` from the
register read), `top ≤ hw` and `hw + room ≤ heap_limit` (T6), `HeapPrem` holds. -/
theorem heapPrem_zonesOf {arch : Arch} {abi : Abi}
    {prog : Prog} {W : Type} {s' : State W}
    {sep : Separated arch abi s'}
    {osep : OffSeparated abi prog s'} {top : Nat}
    {htop : s'.proc.youngLo.toNat ≤ top}
    {htop2 : top ≤ (ctxWord abi s' .heapLimit).toNat}
    {R' : Reads} {arF : Arena} {st4 : certcheck_mach.MState} {hr i6 : U32} {room : U32}
    (hold : RegHolds st4 hr.val i6.val) (hw : BitVec 64) (hreg : R'.reg hr.val = hw)
    (lo : top ≤ hw.toNat)
    (hi : hw.toNat + room.val ≤ (ctxWord abi s' .heapLimit).toNat) :
    HeapPrem (ZonesOf.zonesOf arch abi prog s' sep osep top htop htop2) R' arF st4
      { st4 with heap0 := i6, room := UScalar.hcast .I64 room } := by
  refine heapPrem_set fun E ρ φ hc => ?_
  have hρ : ρ i6.val = hw := by rw [← hc.hm.regs _ _ hold, hreg]
  rw [hρ]
  exact ⟨ZonesOf.fits_of_room abi s' hi,
    ZonesOf.young_of_room arch abi prog s' sep osep top htop htop2 lo hi⟩

end BeamcProofs.CertCheck.GcOpening
