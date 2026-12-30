import BeamcProofs.CertCheck.GcOpening

/-!
# The heap register's bump (`heap_bump_ok`; CUT-HEAP-BUMP, P3 12-19)

A CUT program bumps the heap register after an inline allocation. The cut checker accepts a write
of the heap register only as `heap0 + k` with `0 ≤ kc ≤ k ≤ room` (`certcheck_mach::heap_bump_ok`,
called by `heap_reg_rises` for every register write in `apply_writes`): `heap0` the heap check's
base, `room` the room it gave, `kc` the current register's offset from `heap0`. So the register
neither falls nor passes the room.

* `heap_bump_ok_spec`: what an accepted bump is, on the checker's nodes;
* `heap_bump_ok_sound`: under a valuation respecting the address shapes (`AddrVal`), the new
  register word is `ρ heap0 + kv` and the current one `ρ heap0 + kc`, with `kc ≤ kv ≤ room`.

* `bump_mem_of_region`: with the room's words in the allocation zone (`RegionFacts.alloc`) and
  every range of the zone inside `[y, L)` (`y` the machine's `youngLo`, `L` the heap limit;
  `zonesOf_alloc_mem` at a collection), the new register word is in `[y, L]`, with no wrap
  assumption: the first hop's `HeapStep` (CUT-HEAP-BUMP);
* `bump_le_of_region`: its upper half, with the room's words in the allocation zone (`RegionFacts.alloc`) and
  every word of the zone ending at or below `L` (ZONE-ALLOC (1); `zonesOf_alloc_le` at a
  collection, `L` the heap limit), the new register word is at most `L`;
* `heap_bump_le`: the same from the heap check's room under the limit without wrap, `(ρ heap0).toNat + room ≤ lim` (E2-ROOM, the `hi` argument of
  `GcOpening.heapPrem_zonesOf` on main), the new register word is at most `lim`: the upper half of
  the first hop's `HeapStep` (`ρ heap0 + kv.bv` is addition mod 2^64, so both facts are needed), with the `ctx`
  heap-limit word unchanged from the heap check to the bump.
-/

namespace BeamcProofs.CertCheck.HeapBump

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.MemReadSem

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

/-- **An accepted bump** (`heap_bump_ok` returned `true`): `heap0` set, `room > 0`, the current
register and the new value at offsets `0 ≤ kc ≤ kv ≤ room` from `heap0` (`kc >= 0`: the fail-closed
check of CUT-HEAP-BUMP), and the step `kv - kc` a multiple of 8 (HEAP-BUMP-8). -/
theorem heap_bump_ok_spec {ar : Arena} {st : certcheck_mach.MState} {v : Std.U32}
    (h : certcheck_mach.heap_bump_ok ar st v = ok true) :
    st.heap0 ≠ ssa_sym.sym.NONE ∧ (0#i64 : Std.I64).val < st.room.val ∧
    ∃ (cur : Std.U32) (kc kv : Std.I64), certcheck_mach.heap_now st = ok cur ∧
      cur ≠ ssa_sym.sym.NONE ∧
      certcheck_mach.base_off ar cur = ok (st.heap0, kc) ∧
      certcheck_mach.base_off ar v = ok (st.heap0, kv) ∧ 0 ≤ kc.val ∧ kc.val ≤ kv.val ∧
      kv.val ≤ st.room.val ∧ (kv.val - kc.val) % 8 = 0 := by
  unfold certcheck_mach.heap_bump_ok at h
  split at h
  · cases Result.ok_injective h
  rename_i h0
  split at h
  · cases Result.ok_injective h
  rename_i hr
  obtain ⟨cur, hcur, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  rename_i hcn
  obtain ⟨⟨bv, kv⟩, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨bc, kc⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  -- the extracted `let (bc, kc) := (bc, kc)` is not reduced by `simp`/`dsimp`: restate it (defeq)
  replace h : (if bv = st.heap0 then (if bc = st.heap0 then (if kc ≥ 0#i64 then (if kv ≥ kc then
      (if kv ≤ st.room then (do let i ← kv - kc; let i1 ← i % 8#i64; ok (decide (i1 = 0#i64)))
        else ok false) else ok false) else ok false) else ok false) else ok false) = ok true := h
  split at h
  case isFalse => cases Result.ok_injective h
  rename_i hbv
  split at h
  case isFalse => cases Result.ok_injective h
  rename_i hbc
  split at h
  case isFalse => cases Result.ok_injective h
  rename_i hk0
  split at h
  case isFalse => cases Result.ok_injective h
  rename_i hk
  split at h
  case isFalse => cases Result.ok_injective h
  rename_i hle
  -- `subst` reorders the shadowed `h`s: name the last one first
  have h9 := h
  subst hbv hbc
  have hr' : ¬ st.room.val ≤ (0#i64 : Std.I64).val := hr
  have hk0' : (0#i64 : Std.I64).val ≤ kc.val := hk0
  have hk' : kc.val ≤ kv.val := hk
  have hle' : kv.val ≤ st.room.val := hle
  have h8 : (kv.val - kc.val) % 8 = 0 := by
    obtain ⟨i, hi, h9⟩ := (bind_eq_ok _ _ _).mp h9
    obtain ⟨i1, hi1, h9⟩ := (bind_eq_ok _ _ _).mp h9
    have h1 : i1 = 0#i64 := by simpa using Result.ok_injective h9
    have ei : i.val = kv.val - kc.val := by
      have := IScalar.sub_equiv kv kc; rw [hi] at this; simp at this; exact this.2.2.1
    have hy : (8#i64 : Std.I64).val ≠ 0 := by decide
    have hs := IScalar.rem_spec i hy
    rw [hi1] at hs
    have hm : i1.val = Int.tmod i.val (8#i64 : Std.I64).val := by simpa using hs
    rw [h1, show ((8#i64 : Std.I64).val) = 8 from by decide,
      Int.tmod_eq_emod_of_nonneg (by omega), ei] at hm
    exact hm.symm
  exact ⟨h0, by omega, cur, kc, kv, hcur, hcn, hc, hv, by simpa using hk0', hk', hle', h8⟩

/-- **An accepted bump's words**: under `AddrVal`, the new register word is `ρ heap0 + kv` and
the current one `ρ heap0 + kc`, `kc ≤ kv ≤ room`. -/
theorem heap_bump_ok_sound {ρ : Std.U32 → BitVec 64} {ar : Arena} (val : AddrVal ρ ar)
    {st : certcheck_mach.MState} {v : Std.U32}
    (h : certcheck_mach.heap_bump_ok ar st v = ok true) :
    ∃ (cur : Std.U32) (kc kv : Std.I64), certcheck_mach.heap_now st = ok cur ∧
      ρ cur = ρ st.heap0 + kc.bv ∧ ρ v = ρ st.heap0 + kv.bv ∧
      kc.val ≤ kv.val ∧ kv.val ≤ st.room.val ∧ (0#i64 : Std.I64).val < st.room.val := by
  obtain ⟨-, hr, cur, kc, kv, hcur, -, hc, hv, -, hk, hroom, -⟩ := heap_bump_ok_spec h
  exact ⟨cur, kc, kv, hcur, base_off_sound val hc, base_off_sound val hv, hk, hroom, hr⟩

theorem i64_bv_toNat {k : Std.I64} (h : 0 ≤ k.val) : k.bv.toNat = k.val.toNat := by
  have e : k.val = k.bv.toInt := rfl
  have c := BitVec.toInt_eq_toNat_cond k.bv
  have hlt := k.bv.isLt
  split at c <;> omega

/-- **An accepted bump stays under the limit** (`CUT-HEAP-BUMP`'s word fact): with the register at
the heap check's room under the limit without wrap,
`(ρ heap0).toNat + room ≤ lim` (E2-ROOM, `GcOpening.heapPrem_zonesOf`'s `hi`), the new register
word is at most `lim`, and its offset from `heap0` is non-negative. -/
theorem heap_bump_le {ρ : Std.U32 → BitVec 64} {ar : Arena} (val : AddrVal ρ ar)
    {st : certcheck_mach.MState} {v : Std.U32}
    (h : certcheck_mach.heap_bump_ok ar st v = ok true) {lim : Nat}
    (hi : (ρ st.heap0).toNat + st.room.val.toNat ≤ lim) (hlim : lim < 2 ^ 64) :
    (ρ v).toNat ≤ lim ∧ ∃ kv : Std.I64, certcheck_mach.base_off ar v = ok (st.heap0, kv) ∧
      0 ≤ kv.val := by
  obtain ⟨-, -, cur, kc, kv, hcur, -, hc, hv, hkc, hk, hroom, -⟩ := heap_bump_ok_spec h
  have hkv : 0 ≤ kv.val := by omega
  refine ⟨?_, kv, hv, hkv⟩
  rw [base_off_sound val hv, BitVec.toNat_add, i64_bv_toNat hkv]
  have : (ρ st.heap0).toNat + kv.val.toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this]
  omega

/-- A word `[ρ heap0 + j, +1)` of the heap check's room (`0 ≤ j < room`) is a `HeapWord`, so
`RegionFacts.alloc` puts it in `Zn.alloc`. -/
theorem heapWord_one {st : certcheck_mach.MState} {j : Int} (hj0 : 0 ≤ j) (hj : j < st.room.val) :
    ∃ k : Std.I64, k.val = j ∧ BeamcProofs.CertCheck.Region.HeapWord st.heap0 k 1#u8 st := by
  have hrm : st.room.val ≤ 9223372036854775807 := by
    have := st.room.hmax; simp [IScalar.max] at this ⊢; omega
  let k : Std.I64 := ⟨BitVec.ofInt 64 j⟩
  have hk : k.val = j := by
    show (BitVec.ofInt 64 j).toInt = j
    rw [BitVec.toInt_ofInt]; simp only [Int.bmod]; split <;> omega
  refine ⟨k, hk, rfl, ?_, ?_, ?_⟩
  · show (0#i64 : Std.I64).val < st.room.val; simp; omega
  · show (0#i64 : Std.I64).val ≤ k.val; simp; omega
  · show (core.num.I64.saturating_add k (UScalar.hcast .I64 1#u8)).val ≤ st.room.val
    rw [BeamcProofs.CertCheck.GcOpening.sat_val,
      BeamcProofs.CertCheck.GcOpening.hcast_val _ (by simp), hk]
    simp; omega

/-- **An accepted bump stays inside the allocation zone's bounds** (`CUT-HEAP-BUMP`, the word fact
of `HeapStep`): if every range of `Zn.alloc` lies in `[y, L)`, `L < 2^64`, and the room's words are in
`Zn.alloc` (`RegionFacts.alloc`), an accepted bump to `heap0 + kv` with `kv ≥ kc ≥ 0` (the
fail-closed `kc >= 0` of `heap_bump_ok`) leaves the register word in `[y, L]`. No
wrap assumption: for `kv ≥ 1` the word just below the new register, `[ρ heap0 + (kv - 1), +1)`, is
in `Zn.alloc`, so it ends at most `L` without wrapping, and the register is its end; for `kv = 0`
the register is `ρ heap0`, the start of the room's first word. -/
theorem bump_mem_of_region {Zn : BeamcProofs.CertCheck.Region.Zones} {E : BeamcProofs.SsaSym.W.WEnv}
    {ρ : Nat → BitVec 64} {st : certcheck_mach.MState}
    (rf : BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st) {y L : Nat} (hL : L < 2 ^ 64)
    (inside : ∀ a w, Zn.alloc a w → y ≤ a ∧ a + w ≤ L) {ar : Arena} (val : AddrVal (fun u => ρ u.val) ar)
    {v : Std.U32} (h : certcheck_mach.heap_bump_ok ar st v = ok true) :
    y ≤ (ρ v.val).toNat ∧ (ρ v.val).toNat ≤ L := by
  obtain ⟨-, hr, cur, kc, kv, hcur, -, hc, hv, hkc, hk, hroom, -⟩ := heap_bump_ok_spec h
  have hvw : ρ v.val = ρ st.heap0.val + kv.bv := base_off_sound (ρ := fun u => ρ u.val) val hv
  by_cases h0 : kv.val = 0
  · obtain ⟨k, hkv, hw⟩ := heapWord_one (st := st) (j := 0) le_rfl (by simp at hr; omega)
    obtain ⟨-, hz⟩ := rf.alloc st.heap0 k 1#u8 (by decide) hw
    have hb := inside _ _ hz
    have hk0 : k.bv = 0 := by
      have : k.bv.toInt = 0 := hkv
      exact BitVec.eq_of_toInt_eq (by simpa using this)
    have hkv0 : kv.bv = 0 := by
      have : kv.bv.toInt = 0 := h0
      exact BitVec.eq_of_toInt_eq (by simpa using this)
    rw [hvw, hkv0]; rw [hk0] at hb; simp at hb ⊢; omega
  · obtain ⟨k, hkv, hw⟩ := heapWord_one (st := st) (j := kv.val - 1) (by omega) (by omega)
    obtain ⟨-, hz⟩ := rf.alloc st.heap0 k 1#u8 (by decide) hw
    obtain ⟨hlo, hb⟩ := inside _ _ hz
    simp only [show ((1#u8 : Std.U8).val) = 1 from rfl] at hb
    have hsum : kv.bv = k.bv + 1#64 := by
      apply BitVec.eq_of_toInt_eq
      have e1 : kv.bv.toInt = kv.val := rfl
      have e2 : k.bv.toInt = k.val := rfl
      rw [e1, BitVec.toInt_add, e2, hkv]
      have := kv.hmin; have := kv.hmax
      simp [IScalar.min, IScalar.max] at * <;> first | omega | (rw [Int.bmod_def]; split <;> omega)
    rw [hvw, hsum, ← BitVec.add_assoc, BitVec.toNat_add]
    have : (ρ st.heap0.val + k.bv).toNat + 1 < 2 ^ 64 := by omega
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := 1) (by decide), Nat.mod_eq_of_lt this]
    exact ⟨by omega, hb⟩

/-- The upper half of `bump_mem_of_region`. -/
theorem bump_le_of_region {Zn : BeamcProofs.CertCheck.Region.Zones} {E : BeamcProofs.SsaSym.W.WEnv}
    {ρ : Nat → BitVec 64} {st : certcheck_mach.MState}
    (rf : BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st) {L : Nat} (hL : L < 2 ^ 64)
    (below : ∀ a w, Zn.alloc a w → a + w ≤ L) {ar : Arena} (val : AddrVal (fun u => ρ u.val) ar)
    {v : Std.U32} (h : certcheck_mach.heap_bump_ok ar st v = ok true) :
    (ρ v.val).toNat ≤ L :=
  (bump_mem_of_region (y := 0) rf hL (fun a w hz => ⟨Nat.zero_le _, below a w hz⟩) val h).2

/-- **The machine's allocation zone ends at the heap limit** (ZONE-ALLOC (1) at a collection):
every range of `zonesOf … s … top`'s `alloc` (`allocZ`, `[top, heap_limit)`) ends at or below `s`'s
heap limit. -/
theorem zonesOf_alloc_le {arch : BeamcProofs.Sim.MachEv.Arch} {abi : BeamcProofs.Sim.MachEv.Abi}
    {prog : BeamcProofs.Sim.MachEv.Prog} {W : Type} {s : BeamcProofs.Sim.MachEv.State W}
    {sep : BeamcProofs.Sim.MachEv.Separated arch abi s}
    {osep : BeamcProofs.Sim.MachEv.OffSeparated abi prog s} {top : Nat}
    {htop : s.proc.youngLo.toNat ≤ top}
    {htop2 : top ≤ (BeamcProofs.Sim.MachEv.ctxWord abi s .heapLimit).toNat} :
    ∀ a w, (ZonesOf.zonesOf arch abi prog s sep osep top htop htop2).alloc a w →
      a + w ≤ (BeamcProofs.Sim.MachEv.ctxWord abi s .heapLimit).toNat :=
  fun _ _ h => h.2.2

/-- The same zone lies in `[youngLo, heap_limit)`: `bump_mem_of_region`'s `inside`. -/
theorem zonesOf_alloc_mem {arch : BeamcProofs.Sim.MachEv.Arch} {abi : BeamcProofs.Sim.MachEv.Abi}
    {prog : BeamcProofs.Sim.MachEv.Prog} {W : Type} {s : BeamcProofs.Sim.MachEv.State W}
    {sep : BeamcProofs.Sim.MachEv.Separated arch abi s}
    {osep : BeamcProofs.Sim.MachEv.OffSeparated abi prog s} {top : Nat}
    {htop : s.proc.youngLo.toNat ≤ top}
    {htop2 : top ≤ (BeamcProofs.Sim.MachEv.ctxWord abi s .heapLimit).toNat} :
    ∀ a w, (ZonesOf.zonesOf arch abi prog s sep osep top htop htop2).alloc a w →
      s.proc.youngLo.toNat ≤ a ∧
        a + w ≤ (BeamcProofs.Sim.MachEv.ctxWord abi s .heapLimit).toNat :=
  fun _ _ h => ⟨Nat.le_trans htop h.2.1, h.2.2⟩

end BeamcProofs.CertCheck.HeapBump
