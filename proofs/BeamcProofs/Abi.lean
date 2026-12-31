/-
ABI & Eterm tagging soundness, proved against the Aeneas model of `beamc_core::abi` (and the
register roles `beamc_core::mach::{X86_REGS, A64_REGS}`), `proofs/BeamcCore/Abi/Funs.lean`.

* primary tags: values, pairwise distinct, exhaustive on `x &&& TAG_PRIMARY_MASK`;
* immediate kinds (small, pid, port, atom, catch, nil, the non-value): every two distinct kinds
  are disjoint sets of words, except that `TERM_THE_NON_VALUE` *is* the catch-tagged word with
  index 0 (`the_non_value_is_catch_zero`); no catch word is ever built by `beamc`;
* `encode_small` is total, exact on the 60-bit fixnum range `[-(2^59), 2^59 - 1]` (decoding
  `t >>ₛ 4` gives the value back), `none` outside it, and injective;
* `encode_atom` / `make_header`: tag preservation and exact round trip of the payload;
* `ProcessCtx` field offsets: 8-byte aligned, pairwise non-overlapping, inside `CTX_SIZE_BYTES`;
* register roles on x86-64 and AArch64: pinned (`ctx`, `reds`, `heap`, `sp`), encoder scratch
  (`s0`, `s1`) and allocatable registers are pairwise disjoint; arguments / returns are
  allocatable; FP allocatable and FP scratch registers are disjoint FP numbers.
-/
import BeamcCore.Abi.Funs
import BeamcProofs.ScalarEval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Abi

open beamc_core BeamcProofs

/-! ## Evaluation of the extracted constants -/

/-! ## Primary tags -/

theorem primary_tag_values :
    abi.TAG_PRIMARY_MASK.val = 3 ∧ abi.TAG_PRIMARY_HEADER.val = 0 ∧
    abi.TAG_PRIMARY_LIST.val = 1 ∧ abi.TAG_PRIMARY_BOXED.val = 2 ∧
    abi.TAG_PRIMARY_IMMED.val = 3 := by
  simp only [abi.TAG_PRIMARY_MASK, abi.TAG_PRIMARY_HEADER, abi.TAG_PRIMARY_LIST,
    abi.TAG_PRIMARY_BOXED, abi.TAG_PRIMARY_IMMED]
  decide

/-- The four primary tags are pairwise distinct. -/
theorem primary_tags_distinct :
    [abi.TAG_PRIMARY_HEADER.val, abi.TAG_PRIMARY_LIST.val, abi.TAG_PRIMARY_BOXED.val,
      abi.TAG_PRIMARY_IMMED.val].Nodup := by
  simp only [abi.TAG_PRIMARY_HEADER, abi.TAG_PRIMARY_LIST, abi.TAG_PRIMARY_BOXED,
    abi.TAG_PRIMARY_IMMED]
  decide

/-- Every word has exactly one primary tag: `x &&& TAG_PRIMARY_MASK` is one of the four tags
(and they are pairwise distinct, `primary_tags_distinct`). -/
theorem primary_tag_exhaustive (x : Std.U64) :
    (x &&& abi.TAG_PRIMARY_MASK) = abi.TAG_PRIMARY_HEADER ∨
    (x &&& abi.TAG_PRIMARY_MASK) = abi.TAG_PRIMARY_LIST ∨
    (x &&& abi.TAG_PRIMARY_MASK) = abi.TAG_PRIMARY_BOXED ∨
    (x &&& abi.TAG_PRIMARY_MASK) = abi.TAG_PRIMARY_IMMED := by
  simp only [abi.TAG_PRIMARY_MASK, abi.TAG_PRIMARY_HEADER, abi.TAG_PRIMARY_LIST,
    abi.TAG_PRIMARY_BOXED, abi.TAG_PRIMARY_IMMED]
  have h : (x &&& 3#u64).val < 4 :=
    Nat.lt_of_le_of_lt (by simp only [UScalar.val_and]; exact Nat.and_le_right) (by decide)
  have k : (x &&& 3#u64).val = 0 ∨ (x &&& 3#u64).val = 1 ∨ (x &&& 3#u64).val = 2 ∨
      (x &&& 3#u64).val = 3 := by omega
  rcases k with k | k | k | k
  · exact Or.inl (UScalar.eq_of_val_eq (k.trans rfl))
  · exact Or.inr (Or.inl (UScalar.eq_of_val_eq (k.trans rfl)))
  · exact Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq (k.trans rfl))))
  · exact Or.inr (Or.inr (Or.inr (UScalar.eq_of_val_eq (k.trans rfl))))

/-! ## Immediate kinds -/

/-- Kinds of immediate words, by their tag bits. -/
def isSmall (x : Std.U64) : Prop := x.bv &&& abi.TAG_SMALL_MASK.bv = abi.TAG_SMALL.bv
def isImmed2 (tag : Std.U64) (x : Std.U64) : Prop := x.bv &&& abi.TAG_IMMED2_MASK.bv = tag.bv
def isPid := isImmed2 abi.TAG_PID
def isPort := isImmed2 abi.TAG_PORT
def isAtom := isImmed2 abi.TAG_ATOM
def isCatch := isImmed2 abi.TAG_CATCH
def isNil (x : Std.U64) : Prop := x = abi.TERM_NIL
def isNonValue (x : Std.U64) : Prop := x = abi.TERM_THE_NON_VALUE

theorem immediate_tag_values :
    abi.TAG_SMALL_MASK.val = 0xF ∧ abi.TAG_SMALL.val = 0xF ∧ abi.SMALL_SHIFT.val = 4 ∧
    abi.TAG_IMMED2_MASK.val = 0x3F ∧ abi.TAG_PID.val = 0x03 ∧ abi.TAG_PORT.val = 0x07 ∧
    abi.TAG_ATOM.val = 0x0B ∧ abi.TAG_CATCH.val = 0x13 ∧ abi.TERM_NIL.val = 0x1B ∧
    abi.TERM_THE_NON_VALUE.val = 0x13 ∧ abi.IMMED2_SHIFT.val = 6 := by
  simp only [abi.TAG_SMALL_MASK, abi.TAG_SMALL, abi.SMALL_SHIFT, abi.TAG_IMMED2_MASK,
    abi.TAG_PID, abi.TAG_PORT, abi.TAG_ATOM, abi.TAG_CATCH, abi.TERM_NIL,
    abi.TERM_THE_NON_VALUE, abi.IMMED2_SHIFT]
  decide

/-- Every immediate tag (and the two immediate constants) has primary tag `IMMED`. -/
theorem immediate_tags_are_immed :
    ∀ t ∈ [abi.TAG_SMALL, abi.TAG_PID, abi.TAG_PORT, abi.TAG_ATOM, abi.TAG_CATCH,
      abi.TERM_NIL, abi.TERM_THE_NON_VALUE],
      t.bv &&& abi.TAG_PRIMARY_MASK.bv = abi.TAG_PRIMARY_IMMED.bv := by
  simp only [abi.TAG_SMALL, abi.TAG_PID, abi.TAG_PORT, abi.TAG_ATOM, abi.TAG_CATCH,
    abi.TERM_NIL, abi.TERM_THE_NON_VALUE, abi.TAG_PRIMARY_MASK, abi.TAG_PRIMARY_IMMED]
  decide

/-- The immediate-2 tags of pids, ports, atoms and catches are four distinct 6-bit tags, and
none of them (nor `NIL`) is a small-integer tag. -/
theorem immed2_tags_distinct :
    [abi.TAG_PID.val, abi.TAG_PORT.val, abi.TAG_ATOM.val, abi.TAG_CATCH.val,
      abi.TERM_NIL.val].Nodup ∧
    ∀ t ∈ [abi.TAG_PID, abi.TAG_PORT, abi.TAG_ATOM, abi.TAG_CATCH, abi.TERM_NIL],
      t.bv &&& abi.TAG_SMALL_MASK.bv ≠ abi.TAG_SMALL.bv := by
  simp only [abi.TAG_PID, abi.TAG_PORT, abi.TAG_ATOM, abi.TAG_CATCH, abi.TERM_NIL,
    abi.TAG_SMALL_MASK, abi.TAG_SMALL]
  decide

private theorem and_mask_sub {x c : BitVec 64} {m m' : BitVec 64} (h : x &&& m = c)
    (hm : m &&& m' = m') : x &&& m' = c &&& m' := by
  rw [← h, BitVec.and_assoc, hm]

private theorem small_mask_sub : abi.TAG_IMMED2_MASK.bv &&& abi.TAG_SMALL_MASK.bv =
    abi.TAG_SMALL_MASK.bv := by
  simp only [abi.TAG_IMMED2_MASK, abi.TAG_SMALL_MASK]; decide

/-- A word with an immediate-2 tag other than `TAG_SMALL`'s low nibble is never a small. -/
theorem immed2_not_small {tag x : Std.U64}
    (htag : tag ∈ [abi.TAG_PID, abi.TAG_PORT, abi.TAG_ATOM, abi.TAG_CATCH, abi.TERM_NIL])
    (h : isImmed2 tag x) : ¬ isSmall x := by
  intro hs
  have h1 := and_mask_sub h small_mask_sub
  unfold isSmall at hs
  rw [hs] at h1
  exact immed2_tags_distinct.2 tag htag h1.symm

theorem immed2_disjoint {t1 t2 x : Std.U64} (hne : t1 ≠ t2) (h1 : isImmed2 t1 x)
    (h2 : isImmed2 t2 x) : False := by
  unfold isImmed2 at h1 h2
  rw [h1] at h2
  exact hne ((UScalar.eq_equiv_bv_eq _ _).mpr h2)

/-- Pairwise disjointness of the immediate kinds produced by `beamc` (small integers, pids,
ports, atoms, `[]`, the non-value): a word belongs to at most one of them. -/
theorem immediate_kinds_disjoint (x : Std.U64) :
    let kinds := [isSmall x, isPid x, isPort x, isAtom x, isNil x, isNonValue x]
    ∀ i j : Fin kinds.length, i ≠ j → kinds[i] → kinds[j] → False := by
  intro kinds i j hij hi hj
  have nil_imm : isNil x → isImmed2 abi.TERM_NIL x := by
    intro h; subst h; unfold isImmed2; simp only [abi.TERM_NIL, abi.TAG_IMMED2_MASK]; decide
  have nv_imm : isNonValue x → isImmed2 abi.TAG_CATCH x := by
    intro h; subst h; unfold isImmed2
    simp only [abi.TERM_THE_NON_VALUE, abi.TAG_CATCH, abi.TAG_IMMED2_MASK]; decide
  have tags : ∀ a b : Std.U64, a.val ≠ b.val → a ≠ b := fun a b h e => h (e ▸ rfl)
  have v := immed2_tags_distinct.1
  simp only [abi.TAG_PID, abi.TAG_PORT, abi.TAG_ATOM, abi.TAG_CATCH, abi.TERM_NIL] at v
  have dPP : abi.TAG_PID ≠ abi.TAG_PORT := by simp only [abi.TAG_PID, abi.TAG_PORT]; decide
  have dPA : abi.TAG_PID ≠ abi.TAG_ATOM := by simp only [abi.TAG_PID, abi.TAG_ATOM]; decide
  have dPN : abi.TAG_PID ≠ abi.TERM_NIL := by simp only [abi.TAG_PID, abi.TERM_NIL]; decide
  have dPC : abi.TAG_PID ≠ abi.TAG_CATCH := by simp only [abi.TAG_PID, abi.TAG_CATCH]; decide
  have dOA : abi.TAG_PORT ≠ abi.TAG_ATOM := by simp only [abi.TAG_PORT, abi.TAG_ATOM]; decide
  have dON : abi.TAG_PORT ≠ abi.TERM_NIL := by simp only [abi.TAG_PORT, abi.TERM_NIL]; decide
  have dOC : abi.TAG_PORT ≠ abi.TAG_CATCH := by simp only [abi.TAG_PORT, abi.TAG_CATCH]; decide
  have dAN : abi.TAG_ATOM ≠ abi.TERM_NIL := by simp only [abi.TAG_ATOM, abi.TERM_NIL]; decide
  have dAC : abi.TAG_ATOM ≠ abi.TAG_CATCH := by simp only [abi.TAG_ATOM, abi.TAG_CATCH]; decide
  have dNC : abi.TERM_NIL ≠ abi.TAG_CATCH := by simp only [abi.TERM_NIL, abi.TAG_CATCH]; decide
  have nsP := immed2_not_small (tag := abi.TAG_PID) (by simp) (x := x)
  have nsO := immed2_not_small (tag := abi.TAG_PORT) (by simp) (x := x)
  have nsA := immed2_not_small (tag := abi.TAG_ATOM) (by simp) (x := x)
  have nsN := immed2_not_small (tag := abi.TERM_NIL) (by simp) (x := x)
  have nsC := immed2_not_small (tag := abi.TAG_CATCH) (by simp) (x := x)
  clear tags v
  fin_cases i <;> fin_cases j <;> simp [kinds] at hij hi hj <;>
    first
    | exact nsP hi hj | exact nsP hj hi | exact nsO hi hj | exact nsO hj hi
    | exact nsA hi hj | exact nsA hj hi | exact nsN (nil_imm hi) hj | exact nsN (nil_imm hj) hi
    | exact nsC (nv_imm hi) hj | exact nsC (nv_imm hj) hi
    | exact immed2_disjoint dPP hi hj | exact immed2_disjoint dPP hj hi
    | exact immed2_disjoint dPA hi hj | exact immed2_disjoint dPA hj hi
    | exact immed2_disjoint dPN hi (nil_imm hj) | exact immed2_disjoint dPN hj (nil_imm hi)
    | exact immed2_disjoint dPC hi (nv_imm hj) | exact immed2_disjoint dPC hj (nv_imm hi)
    | exact immed2_disjoint dOA hi hj | exact immed2_disjoint dOA hj hi
    | exact immed2_disjoint dON hi (nil_imm hj) | exact immed2_disjoint dON hj (nil_imm hi)
    | exact immed2_disjoint dOC hi (nv_imm hj) | exact immed2_disjoint dOC hj (nv_imm hi)
    | exact immed2_disjoint dAN hi (nil_imm hj) | exact immed2_disjoint dAN hj (nil_imm hi)
    | exact immed2_disjoint dAC hi (nv_imm hj) | exact immed2_disjoint dAC hj (nv_imm hi)
    | exact immed2_disjoint dNC (nil_imm hi) (nv_imm hj)
    | exact immed2_disjoint dNC (nil_imm hj) (nv_imm hi)

/-- The catch tag is disjoint from small integers, pids, ports, atoms and `[]`. -/
theorem catch_disjoint (x : Std.U64) (h : isCatch x) :
    ¬ isSmall x ∧ ¬ isPid x ∧ ¬ isPort x ∧ ¬ isAtom x ∧ ¬ isNil x := by
  refine ⟨immed2_not_small (by simp) h, fun h' => ?_, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
  · exact immed2_disjoint (by simp only [abi.TAG_CATCH, abi.TAG_PID]; decide) h h'
  · exact immed2_disjoint (by simp only [abi.TAG_CATCH, abi.TAG_PORT]; decide) h h'
  · exact immed2_disjoint (by simp only [abi.TAG_CATCH, abi.TAG_ATOM]; decide) h h'
  · subst h'
    unfold isCatch isImmed2 at h
    revert h
    simp only [abi.TERM_NIL, abi.TAG_CATCH, abi.TAG_IMMED2_MASK]; decide

/-- Finding: the frozen ABI's non-value *is* the catch-tagged word with index 0
(`TERM_THE_NON_VALUE == TAG_CATCH`), so a catch word with index 0 would be indistinguishable
from the non-value. `beamc` never builds catch words (`TAG_CATCH` is not referenced outside
`abi.rs`), so no compiled term is ambiguous. -/
theorem the_non_value_is_catch_zero :
    abi.TERM_THE_NON_VALUE = abi.TAG_CATCH ∧ isCatch abi.TERM_THE_NON_VALUE := by
  simp only [isCatch, isImmed2, abi.TERM_THE_NON_VALUE, abi.TAG_CATCH, abi.TAG_IMMED2_MASK]
  decide

/-! ## Small integers: `encode_small` -/

/-- Decoding of a small-integer word: arithmetic shift right by `SMALL_SHIFT`. -/
def smallValue (t : Std.U64) : Int := (t.bv.sshiftRight 4).toInt

def smallMin : Int := -(2 ^ 59)
def smallMax : Int := 2 ^ 59 - 1

/-- The encoded word `(v << 4) | 0xF`, as a natural number. -/
private theorem small_word_toNat (v : Std.I64) :
    ((v.bv.signExtend 64 <<< 4) ||| 15#64).toNat = (v.bv.toNat * 16) % 2 ^ 64 + 15 := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.signExtend_eq, Nat.shiftLeft_eq]
  have e : (v.bv.toNat * 2 ^ 4) % 2 ^ 64 = 2 ^ 4 * ((v.bv.toNat * 16 % 2 ^ 64) / 16) := by omega
  rw [e, ← Nat.two_pow_add_eq_or_of_lt (by decide : (15#64).toNat < 2 ^ 4)]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem small_word_decode (v : Std.I64) (h1 : smallMin ≤ v.val) (h2 : v.val ≤ smallMax) :
    (((v.bv.signExtend 64 <<< 4) ||| 15#64).sshiftRight 4).toInt = v.val := by
  simp only [smallMin, smallMax] at h1 h2
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_toNat_cond, small_word_toNat,
    Int.shiftRight_eq_div_pow]
  have hv : v.val = v.bv.toInt := rfl
  rw [hv, BitVec.toInt_eq_toNat_cond] at h1 h2 ⊢
  have := v.bv.isLt
  split_ifs at h1 h2 ⊢ <;> omega

private theorem small_word_tag (v : Std.I64) :
    isSmall ⟨(v.bv.signExtend 64 <<< 4) ||| 15#64⟩ := by
  unfold isSmall
  simp only [abi.TAG_SMALL_MASK, abi.TAG_SMALL]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, small_word_toNat]
  show _ &&& 15 = 15
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem encode_small_prefix (v : Std.I64) :
    abi.encode_small v =
      if v < (-576460752303423488)#i64 then ok none
      else if v > 576460752303423487#i64 then ok none
      else ok (some ⟨(v.bv.signExtend 64 <<< 4) ||| 15#64⟩) := by
  have e1 : (1#i64 <<< 59#i32 : Result Std.I64) = ok 576460752303423488#i64 := rfl
  have e2 : (-. (576460752303423488#i64) : Result Std.I64) = ok (-576460752303423488)#i64 := rfl
  have e3 : (576460752303423488#i64 - 1#i64 : Result Std.I64) = ok 576460752303423487#i64 := rfl
  unfold abi.encode_small
  simp (disch := decide) only [e1, e2, e3, bind_ok, abi.SMALL_SHIFT, abi.TAG_SMALL, ushl_u_ok,
    lift]
  rfl

theorem encode_small_spec (v : Std.I64) :
    if smallMin ≤ v.val ∧ v.val ≤ smallMax then
      ∃ t, abi.encode_small v = ok (some t) ∧ isSmall t ∧ smallValue t = v.val
    else abi.encode_small v = ok none := by
  rw [encode_small_prefix]
  have c1 : v < (-576460752303423488)#i64 ↔ v.val < smallMin := by
    unfold smallMin; exact Iff.rfl
  have c2 : v > 576460752303423487#i64 ↔ smallMax < v.val := by
    unfold smallMax; exact Iff.rfl
  split_ifs with h hlt hgt hlt hgt
  · exfalso; rw [c1] at hlt; omega
  · exfalso; rw [c2] at hgt; omega
  · exact ⟨_, rfl, small_word_tag v, small_word_decode v h.1 h.2⟩
  · rfl
  · rfl
  · exfalso; rw [c1] at hlt; rw [c2] at hgt; omega

/-- `encode_small` never fails (it returns `none` out of range). -/
theorem encode_small_total (v : Std.I64) : ∃ r, abi.encode_small v = ok r := by
  have h := encode_small_spec v
  split at h
  · obtain ⟨t, ht, -⟩ := h; exact ⟨_, ht⟩
  · exact ⟨_, h⟩

/-- Round trip: decoding an encoded small integer gives the integer back; hence
`encode_small` is injective on the fixnum range. -/
theorem encode_small_roundtrip (v : Std.I64) (t : Std.U64)
    (h : abi.encode_small v = ok (some t)) : isSmall t ∧ smallValue t = v.val := by
  have hs := encode_small_spec v
  split at hs
  · obtain ⟨t', ht', hsm, hv⟩ := hs
    rw [ht'] at h
    have : t' = t := by simpa using h
    subst this
    exact ⟨hsm, hv⟩
  · rw [hs] at h; simp at h

theorem encode_small_injective (v1 v2 : Std.I64) (t : Std.U64)
    (h1 : abi.encode_small v1 = ok (some t)) (h2 : abi.encode_small v2 = ok (some t)) :
    v1 = v2 := by
  have a := (encode_small_roundtrip v1 t h1).2
  have b := (encode_small_roundtrip v2 t h2).2
  exact IScalar.eq_of_val_eq (a.symm.trans b)

/-! ## Atoms and headers -/

theorem encode_atom_spec (id : Std.U32) :
    ∃ t, abi.encode_atom id = ok t ∧ isAtom t ∧ t.val = id.val * 64 + 0x0B ∧
      t.val / 64 = id.val := by
  have e : abi.encode_atom id = ok ⟨(id.bv.setWidth 64 <<< 6) ||| 11#64⟩ := by
    unfold abi.encode_atom
    simp (disch := decide) only [abi.IMMED2_SHIFT, abi.TAG_ATOM, ushl_u_ok, lift, bind_ok]
    rfl
  have hv : ((id.bv.setWidth 64 <<< 6) ||| 11#64).toNat = id.val * 64 + 11 := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    have hid : id.bv.toNat < 2 ^ 32 := id.bv.isLt
    have hid' : id.val = id.bv.toNat := rfl
    have : id.bv.toNat % 2 ^ 64 * 2 ^ 6 % 2 ^ 64 = 2 ^ 6 * id.bv.toNat := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; ring
    rw [this, ← Nat.two_pow_add_eq_or_of_lt (by decide : (11#64).toNat < 2 ^ 6)]
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨_, e, ?_, hv, ?_⟩
  · unfold isAtom isImmed2
    simp only [abi.TAG_IMMED2_MASK, abi.TAG_ATOM]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hv]
    show _ &&& 63 = 11
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · show ((id.bv.setWidth 64 <<< 6) ||| 11#64).toNat / 64 = id.val
    rw [hv]; omega

/-- `make_header subtag arity`: primary tag `HEADER`, the subtag field (bits `[5:2]`) is
`subtag`'s, and the arity is recovered exactly by `>> HDR_ARITY_SHIFT` when it fits in the
58 remaining bits. -/
theorem make_header_spec (subtag arity : Std.U64) (ha : arity.val < 2 ^ 58) :
    ∃ h, abi.make_header subtag arity = ok h ∧
      h.bv &&& abi.TAG_PRIMARY_MASK.bv = abi.TAG_PRIMARY_HEADER.bv ∧
      h.val % 64 = subtag.val % 64 / 4 * 4 ∧
      h.val / 64 = arity.val := by
  have e : abi.make_header subtag arity =
      ok ⟨((arity.bv <<< 6) ||| (subtag.bv &&& 60#64)) ||| 0#64⟩ := by
    unfold abi.make_header
    simp (disch := decide) only [abi.HDR_ARITY_SHIFT, abi.HDR_SUBTAG_MASK,
      abi.TAG_PRIMARY_HEADER, ushl_u_ok, lift, bind_ok]
    rfl
  have hs : (subtag.bv &&& 60#64).toNat = subtag.val % 64 / 4 * 4 := by
    rw [BitVec.toNat_and]
    show subtag.val &&& 60 = _
    have h1 : subtag.val &&& 60 = (subtag.val % 64) &&& 60 := by
      rw [← Nat.and_two_pow_sub_one_eq_mod _ 6, Nat.and_assoc]; rfl
    rw [h1]
    have hm : subtag.val % 64 < 64 := Nat.mod_lt _ (by decide)
    generalize subtag.val % 64 = m at hm ⊢
    interval_cases m <;> rfl
  have hv : (((arity.bv <<< 6) ||| (subtag.bv &&& 60#64)) ||| 0#64).toNat =
      arity.val * 64 + subtag.val % 64 / 4 * 4 := by
    rw [BitVec.or_zero, BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have ha' : arity.val = arity.bv.toNat := rfl
    have : arity.bv.toNat * 2 ^ 6 % 2 ^ 64 = 2 ^ 6 * arity.bv.toNat := by
      rw [Nat.mod_eq_of_lt (by omega)]; ring
    rw [this, hs, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  refine ⟨_, e, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [abi.TAG_PRIMARY_MASK, abi.TAG_PRIMARY_HEADER]
    rw [BitVec.toNat_and, hv]
    show _ &&& 3 = 0
    rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · show (((arity.bv <<< 6) ||| (subtag.bv &&& 60#64)) ||| 0#64).toNat % 64 = _
    rw [hv]; omega
  · show (((arity.bv <<< 6) ||| (subtag.bv &&& 60#64)) ||| 0#64).toNat / 64 = _
    rw [hv]; omega

/-! ## Boxed header subtags -/

/-- The sixteen boxed-header subtags `HDR_*` are `k << 2` for `k = 0..15` (in declaration
order): pairwise distinct, inside `HDR_SUBTAG_MASK`, primary tag bits clear. -/
theorem hdr_subtags :
    [abi.HDR_TUPLE, abi.HDR_RESOURCE_BIN, abi.HDR_BIGNUM_POS, abi.HDR_BIGNUM_NEG, abi.HDR_REF,
      abi.HDR_FUN, abi.HDR_FLOAT, abi.HDR_EXPORT, abi.HDR_REFC_BIN, abi.HDR_HEAP_BIN,
      abi.HDR_SUB_BIN, abi.HDR_MAP, abi.HDR_NATIVE_RECORD, abi.HDR_EXT_PID, abi.HDR_EXT_PORT,
      abi.HDR_EXT_REF] =
    (List.range 16).map (fun k => ok (⟨BitVec.ofNat 64 (k * 4)⟩ : Std.U64)) := by
  simp only [abi.HDR_TUPLE, abi.HDR_RESOURCE_BIN, abi.HDR_BIGNUM_POS, abi.HDR_BIGNUM_NEG,
    abi.HDR_REF, abi.HDR_FUN, abi.HDR_FLOAT, abi.HDR_EXPORT, abi.HDR_REFC_BIN, abi.HDR_HEAP_BIN,
    abi.HDR_SUB_BIN, abi.HDR_MAP, abi.HDR_NATIVE_RECORD, abi.HDR_EXT_PID, abi.HDR_EXT_PORT,
    abi.HDR_EXT_REF]
  rfl

/-- A header built from subtag `k << 2` (any of the `HDR_*`) carries exactly `k` in its
subtag field: distinct subtags give distinct headers' subtag fields. -/
theorem make_header_subtag_field (k : Nat) (hk : k < 16) (arity : Std.U64)
    (ha : arity.val < 2 ^ 58) :
    ∃ h, abi.make_header ⟨BitVec.ofNat 64 (k * 4)⟩ arity = ok h ∧ h.val % 64 / 4 = k ∧
      h.val / 64 = arity.val := by
  obtain ⟨h, e, -, hs, ha'⟩ := make_header_spec ⟨BitVec.ofNat 64 (k * 4)⟩ arity ha
  refine ⟨h, e, ?_, ha'⟩
  rw [hs]
  show (BitVec.ofNat 64 (k * 4)).toNat % 64 / 4 * 4 / 4 = k
  rw [BitVec.toNat_ofNat]
  omega

/-! ## `ProcessCtx` layout -/

theorem ctx_derived_constants :
    abi.CTX_OFF_X_EXTRA = ok 232#i32 ∧
    (∃ v, abi.CTX_SIZE_BYTES = ok v ∧ v.val = 240) ∧
    (∃ v, abi.CTX_X_EXTRA_COUNT = ok v ∧ v.val = 240) := by
  have hmax := usize_max_ge
  refine ⟨?_, ?_, ?_⟩
  · have m1 : (16#i32 * 8#i32 : Result Std.I32) = ok 128#i32 := rfl
    have a1 : (104#i32 + 128#i32 : Result Std.I32) = ok 232#i32 := rfl
    have c1 : UScalar.hcast .I32 (16#usize : Std.Usize) = 16#i32 := by
      apply IScalar.eq_of_val_eq
      rw [UScalar.hcast_val_eq]
      have : (16#usize : Std.Usize).val = 16 := by simp
      rw [this]; decide
    unfold abi.CTX_OFF_X_EXTRA
    simp only [abi.CTX_X_REG_COUNT, lift, bind_ok, c1, m1, a1]
  · unfold abi.CTX_SIZE_BYTES
    simp only [abi.CTX_X_REG_COUNT]
    obtain ⟨a, ea, va⟩ := umul_ok (16#usize : Std.Usize) 8#usize (by simp; omega)
    obtain ⟨b, eb, vb⟩ := uadd_ok (104#usize : Std.Usize) a (by simp at va ⊢; omega)
    obtain ⟨c, ec, vc⟩ := uadd_ok b (8#usize : Std.Usize) (by simp at va vb ⊢; omega)
    refine ⟨c, ?_, ?_⟩
    · simp only [ea, eb, ec, bind_ok]
    · simp at va vb vc ⊢; omega
  · unfold abi.CTX_X_EXTRA_COUNT
    simp only [abi.CTX_X_MAX_ARGS, abi.CTX_X_REG_COUNT]
    obtain ⟨a, ea, va⟩ := usub_ok (256#usize : Std.Usize) 16#usize (by simp)
    exact ⟨a, ea, by simp at va ⊢; omega⟩

/-- `ProcessCtx` fields as `(byte offset, byte size)`, in declaration order: the 13 scalar
words, the inline x register file `x_regs[CTX_X_REG_COUNT]`, and `x_extra`. -/
def ctxFields : List (Int × Int) :=
  [(abi.CTX_OFF_HEAP_TOP.val, 8), (abi.CTX_OFF_HEAP_LIMIT.val, 8),
    (abi.CTX_OFF_STACK_LIMIT.val, 8), (abi.CTX_OFF_SCHED_OS_SP.val, 8),
    (abi.CTX_OFF_REDS_LEFT.val, 8), (abi.CTX_OFF_PID.val, 8), (abi.CTX_OFF_EXC_CLASS.val, 8),
    (abi.CTX_OFF_EXC_REASON.val, 8), (abi.CTX_OFF_EXC_TRACE.val, 8),
    (abi.CTX_OFF_CATCH_SP.val, 8), (abi.CTX_OFF_SAVED_PC.val, 8), (abi.CTX_OFF_SAVED_SP.val, 8),
    (abi.CTX_OFF_SCHEDULER_PTR.val, 8), (abi.CTX_OFF_X_REGS.val, (abi.CTX_X_REG_COUNT.val : Int) * 8),
    (232, 8)]

/-- Every field is 8-byte aligned, the fields are laid out in strictly increasing,
non-overlapping order (each ends at or before the next one starts, hence any two distinct
fields are disjoint), and all of them lie inside `CTX_SIZE_BYTES = 240`. -/
theorem ctx_layout :
    (∀ f ∈ ctxFields, f.1 % 8 = 0 ∧ 0 ≤ f.1 ∧ f.1 + f.2 ≤ 240) ∧
    ctxFields.Pairwise (fun a b => a.1 + a.2 ≤ b.1) := by
  simp only [ctxFields, abi.CTX_OFF_HEAP_TOP, abi.CTX_OFF_HEAP_LIMIT, abi.CTX_OFF_STACK_LIMIT,
    abi.CTX_OFF_SCHED_OS_SP, abi.CTX_OFF_REDS_LEFT, abi.CTX_OFF_PID, abi.CTX_OFF_EXC_CLASS,
    abi.CTX_OFF_EXC_REASON, abi.CTX_OFF_EXC_TRACE, abi.CTX_OFF_CATCH_SP, abi.CTX_OFF_SAVED_PC,
    abi.CTX_OFF_SAVED_SP, abi.CTX_OFF_SCHEDULER_PTR, abi.CTX_OFF_X_REGS, abi.CTX_X_REG_COUNT]
  decide

/-! ## Register roles -/

/-- Pinned registers: `ctx`, `reds`, `heap`, `sp`. -/
def pinned (r : mach.RegInfo) : List Nat := [r.ctx.val, r.reds.val, r.heap.val, r.sp.val]
/-- Encoder/selector scratch registers. -/
def scratch (r : mach.RegInfo) : List Nat := [r.s0.val, r.s1.val]
def allocatable (r : mach.RegInfo) : List Nat := r.alloc.val.map (·.val)
def fpAllocatable (r : mach.RegInfo) : List Nat := r.falloc.val.map (·.val)

/-- Register-role soundness of one target: pinned, scratch and allocatable registers are
pairwise disjoint (one duplicate-free list), argument / return registers are allocatable,
allocatable FP registers and the FP scratch registers are distinct FP register numbers
(`FPR_BASE = 32 ≤ r < REG_LIMIT = 64`) and general-purpose registers are below 32. -/
def RolesSound (r : mach.RegInfo) : Prop :=
  (pinned r ++ scratch r ++ allocatable r).Nodup ∧
  (∀ x ∈ r.args.val.map (·.val), x ∈ allocatable r) ∧
  (∀ x ∈ r.rets.val.map (·.val), x ∈ allocatable r) ∧
  (fpAllocatable r ++ [r.fs0.val, r.fs1.val]).Nodup ∧
  (∀ x ∈ fpAllocatable r ++ [r.fs0.val, r.fs1.val], 32 ≤ x ∧ x < 64) ∧
  (∀ x ∈ pinned r ++ scratch r ++ allocatable r, x < 32)

theorem x86_roles_sound : RolesSound mach.X86_REGS := by
  simp only [RolesSound, pinned, scratch, allocatable, fpAllocatable, mach.X86_REGS,
    mach.X86_ALLOC, mach.X86_ARGS, mach.X86_RETS, mach.X86_FALLOC]
  decide

theorem a64_roles_sound : RolesSound mach.A64_REGS := by
  simp only [RolesSound, pinned, scratch, allocatable, fpAllocatable, mach.A64_REGS,
    mach.A64_ALLOC, mach.A64_ARGS, mach.A64_FALLOC]
  decide


/-! ## Linked program tables

These byte offsets model the wire records in `abi_names/tables.rs` and the
14-word descriptor in `beamc_driver::append_entry_glue`. The scalar fields of
the extracted StackMap and Pcln entries supply the width constraints. -/

/-- The eleven descriptor relocations start after the magic and text length. -/
def descriptorRelocs : List Nat := (List.range 11).map (fun i => 16 + 8 * i)

theorem descriptor_relocation_layout (start : Nat) (aligned : start % 8 = 0) :
    (∀ off ∈ descriptorRelocs, (start + off) % 8 = 0 ∧ 16 ≤ off ∧ off + 8 ≤ 104) ∧
    descriptorRelocs.Pairwise (fun a b => a + 8 ≤ b) := by
  constructor
  · intro off ho
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
    have hi' := List.mem_range.mp hi
    omega
  · decide

/-- Relocations in an export row address the code, C ABI and x-entry words. -/
theorem export_relocation_layout {start rows i : Nat} (aligned : start % 8 = 0)
    (hi : i < rows) :
    ∀ off ∈ [16, 24, 32], (start + 8 + 40 * i + off) % 8 = 0 ∧
      start + 8 + 40 * i ≤ start + 8 + 40 * i + off ∧
      start + 8 + 40 * i + off + 8 ≤ start + 8 + 40 * rows := by
  intro off ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> omega

/-- Each record field starts on an eight-byte boundary after the fixed-width
record rows. Its default value occupies the second word of that field. -/
theorem record_default_relocation_layout {start rows fields i : Nat}
    (aligned : start % 8 = 0) (hi : i < fields) :
    (start + 8 + 24 * rows + 16 * i + 8) % 8 = 0 ∧
    start + 8 + 24 * rows + 16 * i + 16 ≤ start + 8 + 24 * rows + 16 * fields := by
  omega

/-- Offset/count pairs for the contiguous payloads of the wire table rows.
The Rust record and StackMap emitters advance a running 'first' counter. -/
def tableRanges (first : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | count :: rest => (first, count) :: tableRanges (first + count) rest

theorem table_ranges_bounds (first : Nat) (counts : List Nat) :
    (∀ row ∈ tableRanges first counts, first ≤ row.1 ∧ row.1 + row.2 ≤ first + counts.sum) ∧
    (tableRanges first counts).Pairwise (fun a b => a.1 + a.2 ≤ b.1) := by
  induction counts generalizing first with
  | nil => simp [tableRanges]
  | cons count counts ih =>
    obtain ⟨hb, hs⟩ := ih (first + count)
    constructor
    · intro row hr
      simp only [tableRanges, List.mem_cons] at hr
      rcases hr with rfl | hr
      · simp
      · have := hb row hr
        simp only [List.sum_cons]
        omega
    · exact List.pairwise_cons.mpr ⟨fun row hr => (hb row hr).1, hs⟩

theorem stack_map_root_layout (entries : List abi.StackMapEntry) :
    let counts := entries.map (fun e => e.roots.val.length)
    let payload := 8 + 16 * entries.length
    (∀ row ∈ tableRanges 0 counts,
      (payload + 4 * row.1) % 4 = 0 ∧
      payload + 4 * row.1 + 4 * row.2 ≤ payload + 4 * counts.sum) ∧
    (tableRanges 0 counts).Pairwise (fun a b => a.1 + a.2 ≤ b.1) := by
  dsimp only
  obtain ⟨hb, hs⟩ := table_ranges_bounds 0 (entries.map (fun e => e.roots.val.length))
  refine ⟨?_, hs⟩
  intro row hr
  have := (hb row hr).2
  omega

theorem pcln_row_layout {start : Nat} (entries : List abi.PclnEntry)
    (aligned : start % 8 = 0) {i : Nat} (hi : i < entries.length) :
    (start + 8 + 24 * i) % 8 = 0 ∧
    start + 8 + 24 * i + 24 ≤ start + 8 + 24 * entries.length := by
  omega

/-- A local PC translated by the function's text base stays inside that
function's linked extent and the enclosing text section. -/
theorem linked_pc_bounds {base size text offset : Nat} (hlocal : offset < size)
    (htext : base + size ≤ text) :
    base ≤ base + offset ∧ base + offset < text := by
  omega

/-- Relocation by a function base preserves the order used by the StackMap
and Pcln lookups. Equal PCs can occur in the wire tables. -/
theorem linked_pc_order (base : Nat) (pcs : List Nat)
    (h : pcs.Pairwise (· ≤ ·)) :
    (pcs.map (base + ·)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  exact h.imp (fun h => Nat.add_le_add_left h base)

/-- The descriptor stores offsets and symbol addresses as u32 and u64 in
different parts of the file. This bound ensures that the last table byte
and every relocation position fit in the object writer's u32 offset. -/
theorem descriptor_offsets_fit {start sectionBytes : Nat}
    (hEnd : start + 112 ≤ sectionBytes) (hSize : sectionBytes ≤ 2 ^ 32) :
    ∀ off ∈ descriptorRelocs, start + off < 2 ^ 32 := by
  intro off ho
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
  have hi' := List.mem_range.mp hi
  omega

end BeamcProofs.Abi
