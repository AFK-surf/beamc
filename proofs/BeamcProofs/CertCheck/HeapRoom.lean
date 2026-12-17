import BeamcProofs.CertCheck.WalkGcStep
import BeamcProofs.CertCheck.ZonesOf

/-!
# E2-ROOM: the heap region a collection opens lies in the young zone (`HeapPrem`)

After an accepted `apply_gc` with `room > 0` the checker reads the heap register (node `i6`, state
`st4`) and opens the heap region `[i6, +room)` (`stF = {st4 with heap0 := i6, room}`, `GcOut`).
`HeapPrem Zn' R' arF st4 stF` asks that every coherent valuation of `st4` in the post-collection
zones `Zn'` puts `stF`'s regions in `Zn'`. Every region of `stF` but the new one is `st4`'s
(`StackWord` / `TermWord` and the `ctx` words read fields `stF` keeps), so they come with `Coh`.
The new one is `[ρ i6 + k, +w)` for `0 ≤ k`, `k + w ≤ room`; `ρ i6` is the heap register's word
(`HoldsM.regs`), so it is the machine's: given that the post-collection young zone covers
`[heap, heap + room)` (`young`, from the machine's `heap_top' + room ≤ heap_limit'`, E2's T6, and
the young generation in `Zn'.heap`), it lies there.
-/

namespace BeamcProofs.CertCheck.HeapRoom

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Region
open BeamcProofs.CertCheck.WalkGcStep

/-- An `i64` built from an in-range integer reads it back. -/
theorem ofInt_val (z : Int) (h0 : -2 ^ 63 ≤ z) (h1 : z < 2 ^ 63) :
    (⟨BitVec.ofInt IScalarTy.I64.numBits z⟩ : I64).val = z := by
  simp only [IScalar.val, BitVec.toInt_ofInt, IScalarTy.numBits]
  exact Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds' 64 z (by decide) (by omega) (by omega)

/-- A saturating `i64` sum of two non-negative values below `2^62` is the plain sum. -/
theorem sat_add_val {k y : I64} (hk : 0 ≤ k.val) (hy : 0 ≤ y.val) (ky : k.val + y.val < 2 ^ 62) :
    (core.num.I64.saturating_add k y).val = k.val + y.val := by
  have lo : IScalar.min .I64 ≤ k.val + y.val := by
    simp only [IScalar.min, IScalarTy.numBits]; omega
  have hi : k.val + y.val ≤ IScalar.max .I64 := by
    simp only [IScalar.max, IScalarTy.numBits]; omega
  simp only [core.num.I64.saturating_add, IScalar.saturating_add]
  rw [min_eq_right hi, max_eq_right lo]
  exact ofInt_val _ (by omega) (by omega)

/-- A saturating `i64` sum of two non-negative values that stays at most `r < 2^62` is the plain
sum. -/
theorem sat_add_le {k y r : I64} (hk : 0 ≤ k.val) (hy : 0 ≤ y.val) (hr : r.val < 2 ^ 62)
    (h : core.num.I64.saturating_add k y ≤ r) : k.val + y.val ≤ r.val := by
  have hle : (core.num.I64.saturating_add k y).val ≤ r.val := by scalar_tac
  by_cases big : k.val + y.val < 2 ^ 62
  · rw [sat_add_val hk hy big] at hle; exact hle
  · exfalso
    have mx : IScalar.max .I64 = 2 ^ 63 - 1 := by simp only [IScalar.max, IScalarTy.numBits]
    have mn : IScalar.min .I64 = -2 ^ 63 := by simp only [IScalar.min, IScalarTy.numBits]
    have hv : (core.num.I64.saturating_add k y).val = min (IScalar.max .I64) (k.val + y.val) := by
      simp only [core.num.I64.saturating_add, IScalar.saturating_add]
      rw [max_eq_right (by rw [mn, mx]; omega)]
      exact ofInt_val _ (by rw [mx]; omega) (by rw [mx]; omega)
    rw [hv, mx] at hle
    omega

/-- An unsigned value below `2^32` keeps its value as an `i64`. -/
theorem hcast_i64_val {ty : UScalarTy} (x : UScalar ty) (h : x.val < 2 ^ 32) :
    (UScalar.hcast .I64 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.numBits]
  exact Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds' 64 _ (by decide) (by omega) (by omega)

variable {Zn' : Zones} {R' : Reads} {arF : Arena} {st4 : MState}

/-- **E2-ROOM.** The heap region a collection opens on the heap register's node lies in the
post-collection heap zone, given that zone covers `[heap, heap + room)` from the heap register's
word (`young`; the machine side: `heap_top' + room ≤ heap_limit'` and the young generation in the
heap zone). -/
theorem heapPrem_of_room {hr : Nat} {i6 : U32} {room : U32}
    (holds : RegHolds st4 hr i6.val)
    (fits : (R'.reg hr).toNat + room.val ≤ 2 ^ 64)
    (young : ∀ a w, (R'.reg hr).toNat ≤ a → a + w ≤ (R'.reg hr).toNat + room.val → 0 < w →
      Zn'.heap a w) :
    HeapPrem Zn' R' arF st4 { st4 with heap0 := i6, room := UScalar.hcast .I64 room } := by
  intro E ρ φ hc
  have hρ : ρ i6.val = R'.reg hr := (hc.hm.regs hr i6.val holds).symm
  have rg := hc.region
  refine ⟨fun k w hw hs => rg.stack k w hw hs, fun k hk => rg.ctx k hk, ?_,
    fun b k w hw ht => rg.term b k w hw ht⟩
  intro b k w hw hh
  obtain ⟨rfl, -, hk0, hend⟩ := hh
  have room32 : room.val < 2 ^ 32 := room.hBounds
  have w8 : w.val < 2 ^ 8 := w.hBounds
  have roomV : (UScalar.hcast .I64 room : I64).val = room.val := hcast_i64_val room room32
  have wv : (UScalar.hcast .I64 w : I64).val = w.val := hcast_i64_val w (by omega)
  have kv : 0 ≤ k.val := by scalar_tac
  have sum : k.val + w.val ≤ room.val := by
    have ks := sat_add_le kv (by rw [wv]; omega) (by rw [roomV]; omega) hend
    rw [wv, roomV] at ks
    exact ks
  have kN : (k.bv.toNat : Int) = k.val := by
    have e : k.val = k.bv.toInt := rfl
    have h := BitVec.toInt_eq_toNat_cond k.bv
    have lt := k.bv.isLt
    rw [e] at kv ⊢
    split at h <;> omega
  have add : (ρ b.val + k.bv).toNat = (R'.reg hr).toNat + k.bv.toNat := by
    rw [hρ, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [add]
  refine ⟨by omega, young _ _ (by omega) (by omega) hw⟩

/-- **E2-ROOM at the machine's zones** (`zonesOf`, #1729): the heap region a collection opens is in
the post-collection young generation when the heap register's word is at least the young
generation's start and `heap + room ≤ heap_limit` (E2's T6 bound after the collection). -/
theorem heapPrem_zonesOf {W : Type} (arch : BeamcProofs.Sim.MachEv.Arch) (abi : BeamcProofs.Sim.MachEv.Abi)
    (prog : BeamcProofs.Sim.MachEv.Prog) (s : BeamcProofs.Sim.MachEv.State W)
    (sep : BeamcProofs.Sim.MachEv.Separated arch abi s)
    (osep : BeamcProofs.Sim.MachEv.OffSeparated abi prog s) {hr : Nat} {i6 : U32} {room : U32} (holds : RegHolds st4 hr i6.val)
    (lo : s.proc.youngLo.toNat ≤ (R'.reg hr).toNat)
    (hi : (R'.reg hr).toNat + room.val ≤ (BeamcProofs.Sim.MachEv.ctxWord abi s .heapLimit).toNat) :
    HeapPrem (ZonesOf.zonesOf arch abi prog s sep osep) R' arF st4
      { st4 with heap0 := i6, room := UScalar.hcast .I64 room } :=
  heapPrem_of_room holds (ZonesOf.fits_of_room abi s hi) (ZonesOf.young_of_room arch abi prog s sep osep lo hi)

/-- **E2-ROOM wired to the machine** (#1603 `RowSem.gcAlloc`, #1777 `Separated` 4th clause): after a
`CallRt GcAlloc` step `s → s'` whose row holds, the heap register of `s'` is in the young generation
(`Separated s'`) and `heap reg + 8 * words ≤ heap_limit` (`RowSem.gcAlloc`, `words` the call's
argument register 1). So the checker's room, when it is at most `8 * words` (`hroom`: segprod's
`heap_room` reads `words` off the same heap check), gives `HeapPrem` at the machine's zones, with no
named premise left. `hR`: the walk's reads after the step are the machine's heap register. -/
theorem heapPrem_gcAlloc {W : Type} (arch : BeamcProofs.Sim.MachEv.Arch) (abi : BeamcProofs.Sim.MachEv.Abi)
    (prog : BeamcProofs.Sim.MachEv.Prog) {s s' : BeamcProofs.Sim.MachEv.State W}
    (sep' : BeamcProofs.Sim.MachEv.Separated arch abi s')
    (osep' : BeamcProofs.Sim.MachEv.OffSeparated abi prog s')
    (sem : (s'.m.regs arch.heapReg).toNat + 8 * (arch.arg s.m 1).toNat ≤
      (BeamcProofs.Sim.MachEv.ctxWord abi s' .heapLimit).toNat)
    {hr : Nat} {i6 : U32} {room : U32} (holds : RegHolds st4 hr i6.val)
    (hR : R'.reg hr = s'.m.regs arch.heapReg) (hroom : room.val ≤ 8 * (arch.arg s.m 1).toNat) :
    HeapPrem (ZonesOf.zonesOf arch abi prog s' sep' osep') R' arF st4
      { st4 with heap0 := i6, room := UScalar.hcast .I64 room } :=
  heapPrem_zonesOf arch abi prog s' sep' osep' holds (by rw [hR]; exact sep'.2.2.2)
    (by rw [hR]; omega)

/-- **The collection's heap region starts in the young generation** (LV / R3 `alloc_word_sound`,
12-17 04:03): after a `CallRt GcAlloc` step, the heap register the walk reads (`hR`) is at least
`youngLo` (#1777 `Separated`'s 4th clause, R-RT-GcAlloc). With `heapPrem_gcAlloc`'s bound, the
ALLOC region `[heap0, heap0 + room)` lies in `[youngLo, heap_limit)`. -/
theorem youngLo_le_heap0_gcAlloc {W : Type} {arch : BeamcProofs.Sim.MachEv.Arch}
    {abi : BeamcProofs.Sim.MachEv.Abi} {s' : BeamcProofs.Sim.MachEv.State W}
    (sep' : BeamcProofs.Sim.MachEv.Separated arch abi s') {hr : Nat}
    (hR : R'.reg hr = s'.m.regs arch.heapReg) :
    s'.proc.youngLo.toNat ≤ (R'.reg hr).toNat := by
  rw [hR]; exact sep'.2.2.2

end BeamcProofs.CertCheck.HeapRoom
