/-
Proof tools for instruction decoders over `BitVec n` words, without `bv_decide`:

* `bitblast` proves a `BitVec` identity whose two sides are built from `&&&`, `|||`, `<<<`,
  `>>>`, `~~~`, `setWidth`, `extractLsb'` and literals, by extensionality and a case split on
  the (bounded) bit index;
* `decode_with h` resolves a decoder's cascade of `if w &&& m = p then ...` tests from the fixed
  bits `h : w &&& M = P` of the decoded word (`mask_cond`): every test reduces to closed
  `BitVec` arithmetic, or the decoder is ambiguous and the tactic fails.
-/
import Aeneas
import Mathlib.Tactic.IntervalCases

namespace BeamcProofs

/-- Split a word equality into the bits selected by `M` and the others. -/
theorem eq_split {n} (x y M : BitVec n) :
    x = y ↔ (x &&& M = y &&& M ∧ x &&& ~~~M = y &&& ~~~M) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    ext i hi
    have a := congrArg (·[i]) h1
    have b := congrArg (·[i]) h2
    simp only [BitVec.getElem_and, BitVec.getElem_not] at a b
    cases hm : M[i] <;> simp_all

/-- `w &&& a = b`, kept folded so that `mask_cond` does not rewrite its own output. -/
def maskRest {n} (w a b : BitVec n) : Prop := w &&& a = b

instance {n} (w a b : BitVec n) : Decidable (maskRest w a b) :=
  inferInstanceAs (Decidable (w &&& a = b))

theorem maskRest_zero {n} (w b : BitVec n) : maskRest w 0#n b ↔ b = 0#n := by
  unfold maskRest; rw [BitVec.and_zero]; exact eq_comm

/-- Decide a decoder test `w &&& m = p` from the fixed bits `w &&& M = P` of the word: the bits
of `m` inside `M` are compared on `P`; any bits of `m` outside `M` are left as `maskRest`. -/
theorem mask_cond {n} {w M P : BitVec n} (hM : w &&& M = P) (m p : BitVec n) :
    (w &&& m = p) ↔ (P &&& m = p &&& M ∧ maskRest w (m &&& ~~~M) (p &&& ~~~M)) := by
  unfold maskRest
  rw [eq_split _ _ M, ← hM]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
  · rw [← h1]; ac_rfl
  · rw [← h2]; ac_rfl
  · rw [← h1]; ac_rfl
  · rw [← h2]; ac_rfl

/-- Bits at or above `k` of a bit-vector whose value is below `2 ^ k` are clear. -/
theorem high_zero {n} (x : BitVec n) (k : Nat) (h : x.toNat < 2 ^ k) (j : Nat) (hj : k ≤ j)
    (hjn : j < n) : x[j] = false := by
  rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD, Nat.testBit_eq_false_of_lt]
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hj)

/-- A bounded scalar is the zero-extension of its low `k` bits (used to expose the cleared high
bits of operands to `bitblast`). -/
theorem u32_narrow (x : Aeneas.Std.U32) (k : Nat) (h : x.val < 2 ^ k) (hk : k ≤ 32) :
    ∃ y : BitVec k, x = ⟨y.setWidth 32⟩ := by
  refine ⟨x.bv.setWidth k, ?_⟩
  apply Aeneas.Std.UScalar.eq_of_val_eq
  show x.bv.toNat = ((x.bv.setWidth k).setWidth 32).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have : x.bv.toNat = x.val := rfl
  rw [this, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right
    (by decide) hk))]

/-- Resolve the decoder's `if` cascade on a word with known fixed bits `h : w &&& M = P`. -/
macro "decode_with " h:term : tactic => `(tactic|
  simp (config := {decide := true}) only [mask_cond $h, maskRest_zero, BitVec.reduceAnd,
    BitVec.reduceNot, BitVec.reduceOr, true_and, false_and, and_true, and_false, ite_true,
    ite_false, ↓reduceIte, Bool.false_eq_true, Bool.cond_true, Bool.cond_false])

/-- `decode_with` for decoders that inspect several symbolic bytes, each with its fixed bits. -/
macro "decode_with2 " h1:term ", " h2:term : tactic => `(tactic|
  simp (config := {decide := true}) only [mask_cond $h1, mask_cond $h2, maskRest_zero,
    BitVec.reduceAnd, BitVec.reduceNot, BitVec.reduceOr, true_and, false_and, and_true, and_false,
    ite_true, ite_false, ↓reduceIte, Bool.false_eq_true, Bool.cond_true, Bool.cond_false,
    or_true, true_or, or_false, false_or])

macro "decode_with3 " h1:term ", " h2:term ", " h3:term : tactic => `(tactic|
  simp (config := {decide := true}) only [mask_cond $h1, mask_cond $h2, mask_cond $h3,
    maskRest_zero, BitVec.reduceAnd, BitVec.reduceNot, BitVec.reduceOr, true_and, false_and,
    and_true, and_false, ite_true, ite_false, ↓reduceIte, Bool.false_eq_true, Bool.cond_true,
    Bool.cond_false, or_true, true_or, or_false, false_or])

/-- Bit-level proof of a `BitVec` identity (see the module docstring): every bit is reduced by
a small `simp only` set (literal bits by `BitVec.reduceGetElem`), with `simp_all` as fallback. -/
macro "bitblast" : tactic => `(tactic| (
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_shiftLeft,
    BitVec.getElem_ushiftRight, BitVec.getElem_extractLsb', BitVec.getElem_setWidth,
    BitVec.getElem_not, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_not, BitVec.getLsbD_extractLsb', BitVec.getElem_append,
    BitVec.getLsbD_append]
  interval_cases i <;> (try simp only [BitVec.reduceGetElem, BitVec.reduceGetLsb, Bool.or_false, Bool.false_or,
    Bool.and_false, Bool.false_and, Bool.true_and, Bool.and_true, Bool.or_true, Bool.true_or,
    decide_true, decide_false, Bool.not_true, Bool.not_false, Nat.reduceSub, Nat.reduceAdd,
    Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceGT, Nat.not_lt_zero, Nat.lt_irrefl,
    BitVec.getLsbD_of_ge, Bool.xor_false, Bool.false_xor, Bool.xor_true, Bool.true_xor])
  all_goals first | done | simp_all))

end BeamcProofs
