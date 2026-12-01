/-
Byte-buffer facts shared by the x86-64 and AArch64 emitter proofs: `Vec.push` succeeds while the
buffer stays below `U32.max` bytes (independently of the target's `usize` width), and the
little-endian byte image of a word.
-/
import BeamcProofs.ScalarEval
import Mathlib.Tactic.IntervalCases

open Aeneas Aeneas.Std Result

namespace BeamcProofs

theorem u32_max_eq : U32.max = 4294967295 := by simp [U32.max, U32.numBits]

theorem vec_len_ok {α} (l : List α) (h : l.length ≤ U32.max) : l.length ≤ Usize.max := by
  have := usize_max_ge; rw [UScalar.max_USize_eq] at this
  rw [u32_max_eq] at h
  omega

theorem push_ok {α} (v : alloc.vec.Vec α) (x : α) (h : v.val.length + 1 ≤ U32.max) :
    alloc.vec.Vec.push v x =
      ok (alloc.vec.Vec.from (v.val ++ [x]) (vec_len_ok _ (by simpa using h))) := by
  unfold alloc.vec.Vec.push
  simp [h]

/-- Little-endian bytes of a 32-bit word (`b0` is the least significant byte). -/
def le32 (w : BitVec 32) : List Std.U8 :=
  [⟨w.setWidth 8⟩, ⟨(w >>> 8).setWidth 8⟩, ⟨(w >>> 16).setWidth 8⟩, ⟨(w >>> 24).setWidth 8⟩]

/-- Little-endian bytes of a 64-bit word. -/
def le64 (w : BitVec 64) : List Std.U8 :=
  [⟨w.setWidth 8⟩, ⟨(w >>> 8).setWidth 8⟩, ⟨(w >>> 16).setWidth 8⟩, ⟨(w >>> 24).setWidth 8⟩,
    ⟨(w >>> 32).setWidth 8⟩, ⟨(w >>> 40).setWidth 8⟩, ⟨(w >>> 48).setWidth 8⟩,
    ⟨(w >>> 56).setWidth 8⟩]

theorem cast_low_byte32 (x : BitVec 32) :
    UScalar.cast .U8 (⟨x⟩ &&& 255#u32 : Std.U32) = ⟨x.setWidth 8⟩ := by
  simp only [UScalar.cast]
  congr 1
  show (x &&& 255#32).zeroExtend 8 = x.setWidth 8
  ext i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_and]
  interval_cases i <;> simp

theorem cast_low_byte64 (x : BitVec 64) :
    UScalar.cast .U8 (⟨x⟩ &&& 255#u64 : Std.U64) = ⟨x.setWidth 8⟩ := by
  simp only [UScalar.cast]
  congr 1
  show (x &&& 255#64).zeroExtend 8 = x.setWidth 8
  ext i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_and]
  interval_cases i <;> simp

end BeamcProofs
