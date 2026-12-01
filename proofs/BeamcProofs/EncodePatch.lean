/-
Label fixups of both encoders: `encode::patch_u32 buf pos v` overwrites exactly the four bytes
`[pos, pos + 4)` with the little-endian bytes of `v`, keeps the length and every other byte,
and `encode::read_u32` reads `v` back.
-/
import BeamcCore.Encode.Funs
import BeamcProofs.ScalarEval
import BeamcProofs.BitDecode
import BeamcProofs.EmitCommon

open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace BeamcProofs.Patch

open beamc_core BeamcProofs

/-- Byte `n` (little endian) of `v`. -/
def byteOf (v : BitVec 32) (n : Nat) : Std.U8 := ⟨(v >>> (8 * n)).setWidth 8⟩

/-- Reference model: bytes `n, n+1, …, n+k-1` of `v` written at `p + n, …`. -/
def pset (p : Nat) (v : BitVec 32) : List Std.U8 → Nat → Nat → List Std.U8
  | l, _, 0 => l
  | l, n, k + 1 => pset p v (l.set (p + n) (byteOf v n)) (n + 1) k

theorem pset_length (p : Nat) (v : BitVec 32) (l : List Std.U8) (n k : Nat) :
    (pset p v l n k).length = l.length := by
  induction k generalizing l n with
  | zero => rfl
  | succ k ih => simp [pset, ih]

theorem slice_update_ok (s : Slice Std.U8) (i : Std.Usize) (x : Std.U8) (h : i.val < s.length) :
    ∃ s', Slice.update s i x = ok s' ∧ s'.val = s.val.set i.val x := by
  unfold Slice.update
  have : s.val[i.val]? = some (s.val[i.val]'h) := List.getElem?_eq_getElem h
  rw [this]
  exact ⟨_, rfl, by simp⟩

theorem patch_loop (buf : Slice Std.U8) (pos : Std.Usize) (v : Std.U32)
    (hp : pos.val + 4 ≤ buf.length) :
    ∀ k : Nat, ∀ (i : Std.Usize) (s : Slice Std.U8), i.val + k = 4 → s.length = buf.length →
      ∃ s', encode.patch_u32_loop s pos v i = ok s' ∧ s'.val = pset pos.val v.bv s.val i.val k := by
  have hmax := usize_max_ge
  have hlen := buf.property
  have hmx : UScalar.max .Usize = Usize.max := UScalar.max_USize_eq
  intro k
  induction k with
  | zero =>
    intro i s hi hs
    unfold encode.patch_u32_loop
    rw [loop]
    have : ¬ (i < 4#usize) := by
      intro hc; have : i.val < (4#usize : Std.Usize).val := hc; simp at this; omega
    simp only [encode.patch_u32_loop.body, this, ite_false, bind_ok]
    exact ⟨s, rfl, rfl⟩
  | succ k ih =>
    intro i s hi hs
    unfold encode.patch_u32_loop
    rw [loop]
    have hlt : i < 4#usize := by show i.val < (4#usize : Std.Usize).val; simp; omega
    simp only [encode.patch_u32_loop.body, hlt, ite_true]
    have h8 : (8#usize : Std.Usize).val = 8 := by simp
    have h1 : (1#usize : Std.Usize).val = 1 := by simp
    have h4 : (4#usize : Std.Usize).val = 4 := by simp
    obtain ⟨m, hm, vm⟩ := umul_ok (8#usize : Std.Usize) i (by rw [h8]; omega)
    obtain ⟨sh, hsh⟩ : ∃ sh, (v >>> m : Result Std.U32) = ok sh ∧ sh.bv = v.bv >>> (8 * i.val) := by
      refine ⟨_, ushr_u_ok v m (by rw [vm, h8]; simp; omega), ?_⟩
      show v.bv >>> m.val = _
      rw [vm, h8]
    obtain ⟨a, ha, va⟩ := uadd_ok pos i (by simp only [Slice.length] at hp; omega)
    obtain ⟨s1, hs1, vs1⟩ := slice_update_ok s a (UScalar.cast .U8 (sh &&& 255#u32))
      (by simp only [Slice.length] at hs hp ⊢; omega)
    obtain ⟨j, hj, vj⟩ := uadd_ok i 1#usize (by rw [h1]; omega)
    simp only [hm, bind_ok, hsh.1, lift, ha, hs1, hj]
    obtain ⟨s', h', v'⟩ := ih j s1 (by rw [vj, h1]; omega)
      (by simp only [Slice.length] at hs ⊢; rw [vs1, List.length_set]; exact hs)
    unfold encode.patch_u32_loop at h'
    simp only [encode.patch_u32_loop.body, lift, bind_ok] at h'
    refine ⟨s', h', ?_⟩
    rw [v', vs1]
    have hb : UScalar.cast .U8 (sh &&& 255#u32) = byteOf v.bv i.val := by
      have : sh = ⟨sh.bv⟩ := rfl
      rw [this, cast_low_byte32, hsh.2]; rfl
    simp only [pset, hb, va]
    rw [vj, h1]

theorem pset4_get (p : Nat) (v : BitVec 32) (l : List Std.U8) (hp : p + 4 ≤ l.length)
    (j : Nat) :
    (pset p v l 0 4)[j]? = if p ≤ j ∧ j < p + 4 then some (byteOf v (j - p)) else l[j]? := by
  simp only [pset, List.getElem?_set, List.length_set]
  split_ifs <;> first | rfl | omega | (congr 2; omega)

theorem slice_index_ok (s : Slice Std.U8) (i : Std.Usize) (x : Std.U8) (h : s.val[i.val]? = some x) :
    Slice.index_usize s i = ok x := by
  unfold Slice.index_usize
  rw [show s[i]? = s.val[i.val]? from rfl, h]

/-- `patch_u32` overwrites exactly `[pos, pos + 4)` with the little-endian bytes of `v`. -/
theorem patch_u32_spec (buf : Slice Std.U8) (pos : Std.Usize) (v : Std.U32)
    (hp : pos.val + 4 ≤ buf.length) :
    ∃ b', encode.patch_u32 buf pos v = ok b' ∧ b'.length = buf.length ∧
      (∀ j, b'.val[j]? = if pos.val ≤ j ∧ j < pos.val + 4 then some (byteOf v.bv (j - pos.val))
        else buf.val[j]?) := by
  obtain ⟨b', h', v'⟩ := patch_loop buf pos v hp 4 0#usize buf (by simp) rfl
  refine ⟨b', h', ?_, ?_⟩
  · simp only [Slice.length]; rw [v', pset_length]
  · intro j; rw [v']; exact pset4_get _ _ _ hp j

/-- `read_u32` reads back four little-endian bytes. -/
theorem read_u32_spec (b : Slice Std.U8) (pos : Std.Usize) (v : BitVec 32)
    (hp : pos.val + 4 ≤ b.length)
    (hb : ∀ n, n < 4 → b.val[pos.val + n]? = some (byteOf v n)) :
    encode.read_u32 b pos = ok ⟨v⟩ := by
  have hmax := usize_max_ge
  have hmx : UScalar.max .Usize = Usize.max := UScalar.max_USize_eq
  have hlen := b.property
  simp only [Slice.length] at hp
  unfold encode.read_u32
  obtain ⟨p1, h1, v1⟩ := uadd_ok pos 1#usize (by simp; omega)
  obtain ⟨p2, h2, v2⟩ := uadd_ok pos 2#usize (by simp; omega)
  obtain ⟨p3, h3, v3⟩ := uadd_ok pos 3#usize (by simp; omega)
  simp at v1 v2 v3
  have i0 := slice_index_ok b pos _ (by simpa using hb 0 (by decide))
  have i1 := slice_index_ok b p1 _ (by rw [v1]; exact hb 1 (by decide))
  have i2 := slice_index_ok b p2 _ (by rw [v2]; exact hb 2 (by decide))
  have i3 := slice_index_ok b p3 _ (by rw [v3]; exact hb 3 (by decide))
  simp (disch := decide) only [i0, i1, i2, i3, h1, h2, h3, lift, bind_ok, ushl_lit]
  congr 1
  apply UScalar.eq_of_val_eq
  show BitVec.toNat _ = v.toNat
  congr 1
  simp only [byteOf, UScalar.bv_or, UScalar.cast, BitVec.truncate_eq_setWidth,
    BitVec.zeroExtend_eq_setWidth, UScalarTy.U32_numBits_eq, UScalarTy.U8_numBits_eq]
  bitblast

/-- Patch-then-read: the fixup position reads back the patched value. -/
theorem patch_read_u32 (buf : Slice Std.U8) (pos : Std.Usize) (v : Std.U32)
    (hp : pos.val + 4 ≤ buf.length) :
    ∃ b', encode.patch_u32 buf pos v = ok b' ∧ encode.read_u32 b' pos = ok v := by
  obtain ⟨b', h', hl, hg⟩ := patch_u32_spec buf pos v hp
  refine ⟨b', h', ?_⟩
  rw [read_u32_spec b' pos v.bv (by rw [hl]; exact hp) (fun n hn => by
    rw [hg]; simp only [show pos.val ≤ pos.val + n ∧ pos.val + n < pos.val + 4 from ⟨by omega, by omega⟩,
      and_self, ite_true, Nat.add_sub_cancel_left])]

end BeamcProofs.Patch
