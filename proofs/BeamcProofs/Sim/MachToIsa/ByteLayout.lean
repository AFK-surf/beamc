/- Contiguous instruction bytes and the effect of disjoint four-byte backpatches. -/
import BeamcProofs.EncodePatch

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open BeamcProofs

def BytesAt (code : List Std.U8) (pc : Nat) (bytes : List Std.U8) : Prop :=
  ∃ pre post, code = pre ++ bytes ++ post ∧ pre.length = pc

theorem BytesAt.indexed {code pc bs} (h : BytesAt code pc bs) :
    pc + bs.length ≤ code.length ∧ ∀ n, n < bs.length → code[pc + n]? = bs[n]? := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  refine ⟨by simp, ?_⟩
  intro n hn
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left hn]

theorem BytesAt.of_indexed {code : List Std.U8} {pc : Nat} {bs : List Std.U8}
    (hlen : pc + bs.length ≤ code.length) (hb : ∀ n, n < bs.length → code[pc + n]? = bs[n]?) :
    BytesAt code pc bs := by
  have ht : (code.take pc).length = pc := by simp; omega
  refine ⟨code.take pc, code.drop (pc + bs.length), ?_, ht⟩
  rw [List.append_assoc]
  apply List.ext_getElem?
  intro j
  by_cases hj : j < pc
  · rw [List.getElem?_append_left (by rwa [ht]), List.getElem?_take_of_lt hj]
  · have hj' : pc ≤ j := by omega
    rw [List.getElem?_append_right (by rwa [ht]), ht]
    by_cases hmid : j < pc + bs.length
    · have hn : j - pc < bs.length := by omega
      rw [List.getElem?_append_left hn]
      have he := hb (j - pc) hn
      rwa [Nat.add_sub_of_le hj'] at he
    · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
      congr 1
      omega

theorem BytesAt.preserve {old new pc bs} (h : BytesAt old pc bs) (hlen : new.length = old.length)
    (hb : ∀ j, pc ≤ j → j < pc + bs.length → new[j]? = old[j]?) :
    BytesAt new pc bs := by
  obtain ⟨hbound, hget⟩ := h.indexed
  apply BytesAt.of_indexed (by rw [hlen]; exact hbound)
  intro n hn
  rw [hb _ (by omega) (by omega), hget n hn]

theorem BytesAt.append {code p a b} (ha : BytesAt code p a)
    (hb : BytesAt code (p + a.length) b) : BytesAt code p (a ++ b) := by
  obtain ⟨haLen, haGet⟩ := ha.indexed
  obtain ⟨hbLen, hbGet⟩ := hb.indexed
  apply BytesAt.of_indexed (by simpa [List.length_append, Nat.add_assoc] using hbLen)
  intro n hn
  by_cases h : n < a.length
  · rw [List.getElem?_append_left h]; exact haGet n h
  · have hge : a.length ≤ n := by omega
    rw [List.getElem?_append_right hge]
    have hnb : n - a.length < b.length := by simp only [List.length_append] at hn; omega
    have hget := hbGet (n - a.length) hnb
    rwa [Nat.add_assoc, Nat.add_sub_of_le hge] at hget

theorem le32_get (w : BitVec 32) (n : Nat) (h : n < 4) :
    (le32 w)[n]? = some (Patch.byteOf w n) := by
  interval_cases n <;> rfl

/-- After k patches, words at those offsets are final and all other bytes are unchanged. -/
structure PatchedWords (original : List Std.U8) (pos : Nat → Nat) (word : Nat → BitVec 32)
    (k : Nat) (code : List Std.U8) : Prop where
  len : code.length = original.length
  words : ∀ l, l < k → BytesAt code (pos l) (le32 (word l))
  unchanged : ∀ j, (∀ l, l < k → ¬ (pos l ≤ j ∧ j < pos l + 4)) → code[j]? = original[j]?

theorem PatchedWords.step {original code next pos word k} (h : PatchedWords original pos word k code)
    (hloc : pos k + 4 ≤ original.length)
    (hdisj : ∀ l, l < k → pos k + 4 ≤ pos l ∨ pos l + 4 ≤ pos k)
    (hlen : next.length = code.length)
    (hb : ∀ j, next[j]? = if pos k ≤ j ∧ j < pos k + 4 then
      some (Patch.byteOf (word k) (j - pos k)) else code[j]?) :
    PatchedWords original pos word (k + 1) next := by
  constructor
  · exact hlen.trans h.len
  · intro l hl
    by_cases heq : l = k
    · subst l
      apply BytesAt.of_indexed (by rw [hlen, h.len]; simpa [le32] using hloc)
      intro n hn
      have hn' : n < 4 := by simpa [le32] using hn
      rw [hb, ite_eq_left (show pos k ≤ pos k + n ∧ pos k + n < pos k + 4 from ⟨by omega, by omega⟩),
        Nat.add_sub_cancel_left, le32_get _ _ hn']
    · have hlk : l < k := by omega
      apply (h.words l hlk).preserve hlen
      intro j hj hj'
      have hlen' : (le32 (word l)).length = 4 := rfl
      change j < pos l + (le32 (word l)).length at hj'
      rw [hlen'] at hj'
      have hout : ¬ (pos k ≤ j ∧ j < pos k + 4) := by
        intro ha; rcases hdisj l hlk with hd | hd <;> omega
      rw [hb, ite_eq_right hout]
  · intro j hj
    rw [hb, ite_eq_right (hj k (by omega))]
    exact h.unchanged j (fun l hl => hj l (by omega))

end BeamcProofs.Sim
