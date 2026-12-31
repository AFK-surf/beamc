import BeamcProofs.Sim.FullReprFacts
import BeamcProofs.SsaSym.Denote
import BeamcProofs.ScalarEval
import BeamcCore.CertCheck.Funs

/-!
# `W_TYPE_SET`, the representation half: `type_shape` decides a type test on a represented word

`certcheck_mach::path_check::type_shape(code)` gives, for the type test `typeTestVal code`
(`OP_TYPE_TEST + code`), immediate tests `(mask, tag)` and a set of boxed header subtags. Rule 9's
`W_TYPE_SET` reads the test as true iff an immediate test holds on the operand's word, or the
word is boxed and the header word at `w - 2` has one of the subtags (`HDR_SUBTAG_MASK = 60`).

`typeShape_sound`: on a word `w` representing `v` (`FullRepr h w v`), whenever the test is
defined on `v` its value is exactly that. Every `FullRepr` word is in one of the classes of
`classify`: a small (`w % 16 = 15`), an atom (`id·64 + 11`), `[]` (`27`), a local pid
(`n·64 + 3`), a cons pointer (`w % 4 = 1`), or a boxed pointer (`w % 4 = 2`) to a tuple, float,
bignum, (sub-)binary, fun (`closure`, `exportFun`), reference (local, resource or external),
external pid or port (`entity`) or map (`flatMap` / `hamtMap`) header, or a local port
(`n·64 + 7`). Shapes `FullRepr` does not represent (native records) have no word, so both sides
are false for them; the boolean
test (code 15) reads `false` / `true` as atoms `0` / `1` (`atomFalse`, `atomTrue`;
`abi::ATOM_FALSE = 0`), with no atom-table premise.

`fullRepr_boxed_header`: a boxed representation has its header word at `w - 2` (B3's
`holds = true` direction).
-/

namespace BeamcProofs.Sim.ReprRules.TypeShape

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec BeamcProofs.Sim
open BeamcCore.CertCheck

/-! ## Bit facts -/

theorem land_split (x m : Nat) (hx : x < 2 ^ 64)
    (hm : ∀ i < 64, (m.testBit i || (64 : Nat).testBit i) = true) :
    x = (x &&& m) ||| (x &&& 64) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_and]
  by_cases hi : i < 64
  · have := hm i hi
    cases hx' : x.testBit i <;> simp_all
  · have : x.testBit i = false := Nat.testBit_lt_two_pow (by
      have : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      omega)
    simp [this]

theorem land64 (x : Nat) : x &&& 64 = 0 ∨ x &&& 64 = 64 := by
  cases h : x.testBit 6
  · left
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.zero_testBit]
    rw [show (64 : Nat) = 2 ^ 6 from rfl, Nat.testBit_two_pow]
    by_cases hi : 6 = i
    · subst hi; simp [h]
    · simp [hi]
  · right
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and]
    rw [show (64 : Nat) = 2 ^ 6 from rfl, Nat.testBit_two_pow]
    by_cases hi : 6 = i
    · subst hi; simp [h]
    · simp [hi]

/-- `~~~64` as a 64-bit mask (`BOOLEAN_TEST`'s mask). -/
def NOT64 : Nat := 2 ^ 64 - 1 - 64

theorem not64_iff (x : Nat) (hx : x < 2 ^ 64) : x &&& NOT64 = 11 ↔ (x = 11 ∨ x = 75) := by
  constructor
  · intro h
    have sp := land_split x NOT64 hx (by
      intro i hi
      unfold NOT64
      revert i; decide)
    rw [h] at sp
    rcases land64 x with e | e <;> rw [e] at sp
    · left; rw [sp]; decide
    · right; rw [sp]; decide
  · rintro (rfl | rfl) <;> decide

theorem land3 (x : Nat) : x &&& 3 = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2
theorem land15 (x : Nat) : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
theorem land63 (x : Nat) : x &&& 63 = x % 64 := Nat.and_two_pow_sub_one_eq_mod x 6
theorem landMax (x : Nat) (hx : x < 2 ^ 64) : x &&& 18446744073709551615 = x := by
  rw [show (18446744073709551615 : Nat) = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt hx]

theorem land60 (x : Nat) : x &&& 60 = (x % 2 ^ 6) &&& 60 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < 6
  · simp [hi]
  · have : (60 : Nat).testBit i = false := Nat.testBit_lt_two_pow (by
      have : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      omega)
    simp [this]

theorem bv_and_iff (w : BitVec 64) (m t : Nat) (hm : m < 2 ^ 64) (ht : t < 2 ^ 64) :
    w &&& BitVec.ofNat 64 m = BitVec.ofNat 64 t ↔ w.toNat &&& m = t := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt ht]

theorem sub2_toNat {w : BitVec 64} {p : Nat} (hw : w.toNat = p + 2) : (w - 2#64).toNat = p := by
  rw [BitVec.toNat_sub, hw]
  have := w.isLt
  simp only [BitVec.toNat_ofNat]
  omega

theorem and3_iff (w : BitVec 64) : w &&& 3#64 = 2#64 ↔ w.toNat % 4 = 2 := by
  rw [show (3#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 2 - 1) from rfl,
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv_and_iff _ _ _ (by decide) (by decide),
    Nat.and_two_pow_sub_one_eq_mod]

theorem u64_and60 (hd : UInt64) : (hd &&& 60).toNat = hd.toNat &&& 60 := by
  simp [UInt64.toNat_and]

theorem toNat_wordU' (w : BitVec 64) : (wordU w).toNat = w.toNat := by
  unfold wordU; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt w.isLt]

/-! ## The classes of a represented word -/

/-- A boxed header subtag `FullRepr` stores, with the values it is the header of. -/
def BoxedKind (st : Nat) (v : FullVal) : Prop :=
  (st = hdrTuple ∧ ∃ es, v = .tuple es) ∨ (st = hdrFloat ∧ ∃ b, v = .floatBits b) ∨
    ((st = hdrBignumPos ∨ st = hdrBignumNeg) ∧ ∃ n, v = .int n) ∨
    ((st = hdrRefcBin ∨ st = hdrHeapBin ∨ st = hdrSubBin) ∧ ∃ s, v = .bitstring s) ∨
    ((st = hdrFun ∨ st = hdrExport) ∧ ∃ fr env, v = .fn fr env) ∨ (st = hdrMap ∧ ∃ es, v = .map es) ∨
    ((st = hdrRef ∨ st = hdrResourceBin ∨ st = hdrExtRef) ∧ ∃ e, v = .ref e) ∨
    (st = hdrExtPid ∧ ∃ e, v = .pid e) ∨ (st = hdrExtPort ∧ ∃ e, v = .port e)

/-- **The classes of a represented word.** -/
theorem classify {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v) :
    (∃ n, v = .int n ∧ w.toNat % 16 = 15) ∨
    (∃ id, id < 2 ^ 32 ∧ v = .atom id ∧ w.toNat = id * 64 + 11) ∨
    (v = .nil ∧ w.toNat = 27) ∨
    (∃ e n, n < 2 ^ 58 ∧ v = .pid e ∧ w.toNat = n * 64 + 3) ∨
    (∃ a b, v = .cons a b ∧ w.toNat % 4 = 1) ∨
    (w.toNat % 4 = 2 ∧ ∃ st ar, ar < 2 ^ 58 ∧
      h.stable (w - 2#64).toNat = some (makeHeader st ar) ∧ BoxedKind st v) ∨
    (∃ e n, n < 2 ^ 58 ∧ v = .port e ∧ w.toNat = n * 64 + 7) := by
  cases r with
  | @legacy w v hr hc =>
    obtain ⟨old, ro, rfl⟩ := hr
    have hw := toNat_wordU' w
    generalize wordU w = u at ro hw
    cases ro with
    | @small n hn =>
      refine .inl ⟨n, rfl, ?_⟩
      rw [← hw]; exact encodeSmall_toNat_mod n
    | @atom id hid =>
      refine .inr (.inl ⟨id, hid, rfl, ?_⟩)
      rw [← hw]; exact encodeAtom_toNat id hid
    | nil =>
      refine .inr (.inr (.inl ⟨rfl, ?_⟩))
      rw [← hw]; rfl
    | @pid n hn =>
      refine .inr (.inr (.inr (.inl ⟨_, n, hn, rfl, ?_⟩)))
      rw [← hw]; exact encodePid_toNat n hn
    | cons => simp [FullVal.ofVal, isCell] at hc
    | tuple => simp [FullVal.ofVal, isCell] at hc
    | @float p bits al lt hd _ =>
      have hp : w.toNat = p + 2 := by rw [← hw, ptr_toNat al lt (by decide)]
      refine .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, hdrFloat, 1, by decide, ?_, ?_⟩)))))
      · rw [sub2_toNat hp]; exact hd
      · exact .inr (.inl ⟨rfl, _, rfl⟩)
    | @bignum p n limbs al lt _ ln hd _ _ =>
      have hp : w.toNat = p + 2 := by rw [← hw, ptr_toNat al lt (by decide)]
      refine .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, if n < 0 then hdrBignumNeg else hdrBignumPos,
        limbs.length, ln, ?_, ?_⟩)))))
      · rw [sub2_toNat hp]; exact hd
      · refine .inr (.inr (.inl ⟨?_, n, rfl⟩))
        split <;> simp
  | @binary p s al lt b =>
    have hp : (BitVec.ofNat 64 (p + 2)).toNat = p + 2 := bv_ptr_toNat al lt (by decide)
    obtain ⟨st, ar, hst, har, hd⟩ := b.hdr
    refine .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, st, ar, har, ?_, ?_⟩)))))
    · rw [sub2_toNat hp]; exact hd
    · refine .inr (.inr (.inr (.inl ⟨?_, s, rfl⟩)))
      rcases hst with rfl | rfl
      · exact .inr (.inl rfl)
      · exact .inl rfl
  | @subBinary p q size off root s al lt _ _ _ _ hd _ _ _ _ _ =>
    have hp : (BitVec.ofNat 64 (p + 2)).toNat = p + 2 := bv_ptr_toNat al lt (by decide)
    refine .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, hdrSubBin, 3, by decide, ?_, ?_⟩)))))
    · rw [sub2_toNat hp]; exact hd
    · exact .inr (.inr (.inr (.inl ⟨.inr (.inr rfl), s, rfl⟩)))
  | @cons p hw tw hv tv al lt _ _ _ _ =>
    have hp : (BitVec.ofNat 64 (p + 1)).toNat = p + 1 := bv_ptr_toNat al lt (by decide)
    exact .inr (.inr (.inr (.inr (.inl ⟨hv, tv, rfl, by omega⟩))))
  | @tuple p es al lt ln hd _ =>
    have hp : (BitVec.ofNat 64 (p + 2)).toNat = p + 2 := bv_ptr_toNat al lt (by decide)
    refine .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, hdrTuple, es.length, ln, ?_, ?_⟩)))))
    · rw [sub2_toNat hp]; exact hd
    · exact .inl ⟨rfl, es, rfl⟩
  | @closure p fe m index arity hi code caps al lt ln hd _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hp : (BitVec.ofNat 64 (p + 2)).toNat = p + 2 := bv_ptr_toNat al lt (by decide)
    refine .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, hdrFun, caps.length + 1, by omega, ?_, ?_⟩)))))
    · rw [sub2_toNat hp]; exact hd
    · exact .inr (.inr (.inr (.inr (.inl ⟨.inl rfl, _, caps, rfl⟩))))
  | @flatMap p n ks vs al lt hn _ _ hd _ _ _ _ =>
    have hp : (BitVec.ofNat 64 (p + 2)).toNat = p + 2 := bv_ptr_toNat al lt (by decide)
    refine .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, hdrMap, 1 + 2 * n, by omega, ?_, ?_⟩)))))
    · rw [sub2_toNat hp]; exact hd
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, _, rfl⟩)))))
  | @hamtMap p bitmap c es al lt _ hc _ hd _ _ _ _ =>
    have hp : (BitVec.ofNat 64 (p + 2)).toNat = p + 2 := bv_ptr_toNat al lt (by decide)
    refine .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, hdrMap, 2 + c, by omega, ?_, ?_⟩)))))
    · rw [sub2_toNat hp]; exact hd
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, _, rfl⟩)))))
  | @exportFun p m f arity al lt hd _ _ _ _ _ _ =>
    have hp : (BitVec.ofNat 64 (p + 2)).toNat = p + 2 := bv_ptr_toNat al lt (by decide)
    refine .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, hdrExport, 3, by decide, ?_, ?_⟩)))))
    · rw [sub2_toNat hp]; exact hd
    · exact .inr (.inr (.inr (.inr (.inl ⟨.inr rfl, _, [], rfl⟩))))
  | @entity p v al lt r =>
    have hp : (BitVec.ofNat 64 (p + 2)).toNat = p + 2 := bv_ptr_toNat al lt (by decide)
    have kind : ∃ st ar, ar < 2 ^ 58 ∧ h.stable p = some (makeHeader st ar) ∧ BoxedKind st v := by
      cases r with
      | ref2 hd => exact ⟨_, _, by decide, hd, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.inl rfl, _, rfl⟩))))))⟩
      | ref4 hd => exact ⟨_, _, by decide, hd, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.inl rfl, _, rfl⟩))))))⟩
      | resource hd =>
        exact ⟨_, _, by decide, hd, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.inr (.inl rfl), _, rfl⟩))))))⟩
      | extRef _ n5 hd =>
        exact ⟨_, _, by omega, hd, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.inr (.inr rfl), _, rfl⟩))))))⟩
      | extPid hd => exact ⟨_, _, by decide, hd, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, _, rfl⟩)))))))⟩
      | extPort hd => exact ⟨_, _, by decide, hd, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, _, rfl⟩)))))))⟩
    obtain ⟨st, ar, har, hd, k⟩ := kind
    refine .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, st, ar, har, ?_, k⟩)))))
    rw [sub2_toNat hp]; exact hd
  | @port n hn =>
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, n, hn, rfl, by rw [BitVec.toNat_ofNat]; omega⟩)))))

/-- **A boxed representation has its header word at `w - 2`** (B3, rule 9 `TYPE_SET`). -/
theorem fullRepr_boxed_header {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v)
    (hb : w &&& 3#64 = 2#64) : ∃ hd, h.stable (w - 2#64).toNat = some hd := by
  rw [and3_iff] at hb
  rcases classify r with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ |
    ⟨_, _, _, _, hd, _⟩ | ⟨_, _, _, _, e⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨_, hd⟩
  · omega

/-! ## The table `type_shape` returns -/

/-- `type_shape`'s rows: code, `(mask, tag)` immediate tests, boxed subtags (as numbers). -/
def tsTable : List (Nat × List (Nat × Nat) × List Nat) :=
  [(0, [(15, 15)], [8, 12]),
   (1, [], [24]),
   (2, [(15, 15)], [8, 12, 24]),
   (3, [(63, 11)], []),
   (4, [(63, 3)], [52]),
   (5, [], [16, 60, 4]),
   (6, [(63, 7)], [56]),
   (7, [(18446744073709551615, 27)], []),
   (10, [(18446744073709551615, 27), (3, 1)], []),
   (11, [(3, 1)], []),
   (12, [], [0]),
   (13, [], [44]),
   (14, [], [20, 28]),
   (15, [(NOT64, 11)], []),
   (16, [], [48])]

theorem type_shape_table {code : Std.U16} {imms : Slice (Std.U64 × Std.U64)} {subs : Slice Std.U64}
    (hs : certcheck_word.type_shape code = ok (some (imms, subs))) :
    (code.val, imms.val.map (fun p => (p.1.val, p.2.val)), subs.val.map (·.val)) ∈ tsTable := by
  unfold certcheck_word.type_shape at hs
  split at hs
  all_goals first
    | (simp at hs; done)
    | (simp (disch := decide) only [abi.HDR_TUPLE, abi.HDR_RESOURCE_BIN, abi.HDR_BIGNUM_POS, abi.HDR_BIGNUM_NEG,
          abi.HDR_REF, abi.HDR_FUN, abi.HDR_FLOAT, abi.HDR_EXPORT, abi.HDR_MAP,
          abi.HDR_NATIVE_RECORD, abi.HDR_EXT_PID, abi.HDR_EXT_PORT, abi.HDR_EXT_REF,
          abi.TAG_SMALL_MASK, abi.TAG_SMALL, abi.TAG_IMMED2_MASK, abi.TAG_ATOM, abi.TAG_PID,
          abi.TAG_PORT, abi.TERM_NIL, abi.TAG_PRIMARY_MASK, abi.TAG_PRIMARY_LIST,
          certcheck_word.type_shape.BOOLEAN_TEST, abi.encode_atom, abi.ATOM_FALSE,
          abi.IMMED2_SHIFT, BeamcProofs.ushl_lit, BeamcProofs.ushl_u_ok, lift, bind_ok] at hs
       have e := Result.ok_injective hs
       simp only [Option.some.injEq, Prod.mk.injEq] at e
       obtain ⟨rfl, rfl⟩ := e
       subst_vars
       decide)

/-! ## The soundness of a `type_shape` row -/

/-- A boxed header `makeHeader st ar` read through `HDR_SUBTAG_MASK`. -/
theorem hdr_iff {m : Mem} {q st ar : Nat} (hm : m q = some (makeHeader st ar)) (hst : st < 64)
    (har : ar < 2 ^ 58) (h60 : st &&& 60 = st) (s : Nat) :
    (∃ hd : UInt64, m q = some hd ∧ hd.toNat &&& 60 = s) ↔ s = st := by
  constructor
  · rintro ⟨hd, e, hs⟩
    rw [hm] at e; cases e
    rw [makeHeader_toNat st ar hst har, land60, show (ar * 64 + st) % 2 ^ 6 = st by omega, h60] at hs
    exact hs.symm
  · intro e
    rw [e]
    refine ⟨_, hm, ?_⟩
    rw [makeHeader_toNat st ar hst har, land60, show (ar * 64 + st) % 2 ^ 6 = st by omega, h60]

/-- The boxed disjunct over a subtag list: the header's subtag is in the list. -/
theorem box_key {m : Mem} {q st ar : Nat} (hm : m q = some (makeHeader st ar)) (hst : st < 64)
    (har : ar < 2 ^ 58) (h60 : st &&& 60 = st) (L : List Nat) :
    (∃ s ∈ L, ∃ hd : UInt64, m q = some hd ∧ hd.toNat &&& 60 = s) ↔ st ∈ L := by
  constructor
  · rintro ⟨s, hs, e⟩
    rw [(hdr_iff hm hst har h60 s).1 e] at hs; exact hs
  · intro hmem
    exact ⟨st, hmem, (hdr_iff hm hst har h60 st).2 rfl⟩

/-- The right-hand side of `typeShape_sound` over the table's numbers. -/
theorem rhs_iff {h : HeapView} {w : BitVec 64} {imms : Slice (Std.U64 × Std.U64)}
    {subs : Slice Std.U64} :
    ((∃ p ∈ imms.val, w &&& p.1.bv = p.2.bv) ∨
      (w &&& 3#64 = 2#64 ∧ ∃ s ∈ subs.val, ∃ hd, h.stable (w - 2#64).toNat = some hd ∧
        (hd &&& 60).toNat = s.val)) ↔
    ((∃ q ∈ imms.val.map (fun p => (p.1.val, p.2.val)), w.toNat &&& q.1 = q.2) ∨
      (w.toNat % 4 = 2 ∧ ∃ s ∈ subs.val.map (·.val), ∃ hd : UInt64,
        h.stable (w - 2#64).toNat = some hd ∧ hd.toNat &&& 60 = s)) := by
  simp only [List.mem_map, and3_iff, u64_and60]
  apply or_congr
  · constructor
    · rintro ⟨p, hp, e⟩
      refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
      show w.toNat &&& p.1.bv.toNat = p.2.bv.toNat
      rw [← BitVec.toNat_and, e]
    · rintro ⟨_, ⟨p, hp, rfl⟩, e⟩
      refine ⟨p, hp, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]; exact e
  · apply and_congr Iff.rfl
    constructor
    · rintro ⟨s, hs, hd, e1, e2⟩
      exact ⟨_, ⟨s, hs, rfl⟩, hd, e1, e2⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, hd, e1, e2⟩
      exact ⟨s, hs, hd, e1, e2⟩

set_option hygiene false in
/-- Split the table row, read the test's value and decide both sides (used by `typeShape_sound`). -/
local macro "type_rows" : tactic => `(tactic| (
  rcases row with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ <;>
  simp [BeamcProofs.SsaSym.typeTestVal, TypeTest.check, FullVal.typeTestOperand] at ht <;>
  subst ht <;>
  simp [land3, land15, land63, landMax _ wlt, not64_iff _ wlt, atomTrue, atomFalse,
    hdrTuple, hdrFloat, hdrBignumPos, hdrBignumNeg, hdrRefcBin, hdrHeapBin, hdrSubBin, hdrFun, hdrMap,
    hdrExport, hdrRef, hdrResourceBin, hdrExtRef, hdrExtPid, hdrExtPort] <;>
  first | omega | (constructor <;> intro <;> omega)))

/-- **`W_TYPE_SET` on a represented word** (B3's statement; codes `type_shape` answers). -/
theorem typeShape_sound {code : Std.U16} {imms : Slice (Std.U64 × Std.U64)} {subs : Slice Std.U64}
    (hs : certcheck_word.type_shape code = ok (some (imms, subs)))
    {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v) {b : Bool}
    (ht : BeamcProofs.SsaSym.typeTestVal code.val v = some b) :
    b = true ↔ ((∃ p ∈ imms.val, w &&& p.1.bv = p.2.bv) ∨
      (w &&& 3#64 = 2#64 ∧ ∃ s ∈ subs.val, ∃ hd, h.stable (w - 2#64).toNat = some hd ∧
        (hd &&& 60).toNat = s.val)) := by
  rw [rhs_iff]
  have row := type_shape_table hs
  generalize imms.val.map (fun p => (p.1.val, p.2.val)) = L1 at row ⊢
  generalize subs.val.map (·.val) = L2 at row ⊢
  generalize code.val = c at row ht
  have wlt := w.isLt
  simp only [tsTable, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at row
  rcases classify r with ⟨n, rfl, hw⟩ | ⟨id, hid, rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨e, n, hn, rfl, hw⟩ |
      ⟨a, t, rfl, hw⟩ | ⟨hw, st, ar, har, hd, kind⟩ | ⟨e, n, hn, rfl, hw⟩
  rotate_left 5
  -- boxed: the header subtag decides
  · generalize (w - 2#64).toNat = q at hd ⊢
    rcases kind with ⟨rfl, es, rfl⟩ | ⟨rfl, bb, rfl⟩ | ⟨hst, nn, rfl⟩ | ⟨hst, ss, rfl⟩ |
      ⟨hst, fr, env, rfl⟩ | ⟨rfl, ms, rfl⟩ | ⟨hst, e, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩
    · rw [box_key hd (by decide) har (by decide)]; clear hd; type_rows
    · rw [box_key hd (by decide) har (by decide)]; clear hd; type_rows
    · rcases hst with rfl | rfl <;>
        (rw [box_key hd (by decide) har (by decide)]; clear hd; type_rows)
    · rcases hst with rfl | rfl | rfl <;>
        (rw [box_key hd (by decide) har (by decide)]; clear hd; type_rows)
    · rcases hst with rfl | rfl <;>
        (rw [box_key hd (by decide) har (by decide)]; clear hd; type_rows)
    · rw [box_key hd (by decide) har (by decide)]; clear hd; type_rows
    · rcases hst with rfl | rfl | rfl <;>
        (rw [box_key hd (by decide) har (by decide)]; clear hd; type_rows)
    · rw [box_key hd (by decide) har (by decide)]; clear hd; type_rows
    · rw [box_key hd (by decide) har (by decide)]; clear hd; type_rows
  -- immediates and list pointers: never boxed
  all_goals
    have nb : ¬ w.toNat % 4 = 2 := by omega
    simp only [nb, false_and, or_false]
    type_rows

end BeamcProofs.Sim.ReprRules.TypeShape
