import BeamcProofs.Sim.ReprRules.TypeShape

/-!
# `W_TYPE_SET` binary rows (`is_binary` / `is_bitstring`, codes 8 / 9; R3's D5): the representation facts

`mach/type_guard.rs` `binary` decides the two tests on the operand word `w`: boxed (`w & 3 = 2`),
then the header subtag at `w - 2` (`HDR_SUBTAG_MASK = 60`): `REFC_BIN` (32) is a binary;
`HEAP_BIN` (36) is a bitstring of `[w + 6]` bits; `SUB_BIN` (40) is a bitstring of `[w + 6]` bits
when bit 62 of `[w + 14]` (`MATCH_CTX_FLAG`) is clear, and a match context (no term) when set.
Under `FullRepr h w v` (the words it reads are `h.stable`), F-A's five facts (RULES.md, "R3 rules /
D5", "Lean (F-A)"):

1. `binary_not_boxed`: a word that is not boxed represents no bitstring;
2. `binary_refc`: subtag `REFC_BIN` ⇒ a bitstring whose length is a multiple of 8;
3. `binary_heap`: subtag `HEAP_BIN` ⇒ a bitstring of `[w + 6]` bits;
4. `binary_sub`: subtag `SUB_BIN` ⇒ a bitstring of `[w + 6]` bits, and bit 62 of `[w + 14]` is
   clear (`subBinary` stores `off < 2 ^ 62`); `binary_sub_flag_set`: with the bit set there is no
   representation at all, so in particular no bitstring;
5. `binary_other`: any other subtag ⇒ no bitstring.

Addresses are natural numbers (`w.toNat + 6`, `w.toNat + 14`); a `Load` at `w + 6` reads
`(w + 6#64).toNat`, which is the same address when it does not wrap (`add_toNat_of_lt`).
-/

namespace BeamcProofs.Sim.ReprRules.BinaryShape

open BeamcProofs.Spec BeamcProofs.Sim
open BeamcProofs.Sim.ReprRules.TypeShape

/-! ## Lengths -/

theorem ofBytes_length (bs : List UInt8) : (BitSlice.ofBytes bs).bits.length = 8 * bs.length := by
  induction bs with
  | nil => simp [BitSlice.ofBytes]
  | cons b bs ih =>
    simp only [BitSlice.ofBytes, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.length_cons] at ih ⊢
    omega

theorem wordsBytes_length (ws : List UInt64) : (wordsBytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => simp [wordsBytes]
  | cons w ws ih =>
    simp only [wordsBytes, wordBytes, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.length_cons] at ih ⊢
    omega

theorem shr62 (off : Nat) (h : off < 2 ^ 62) : (off >>> 62) % 2 = 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

theorem ofNat_toNat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- A `Load` at `w + k` reads address `w.toNat + k` when it does not wrap. -/
theorem add_toNat_of_lt {w : BitVec 64} {k : Nat} (h : w.toNat + k < 2 ^ 64) :
    (w + BitVec.ofNat 64 k).toNat = w.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]

/-! ## The bitstring representations -/

/-- A represented bitstring is a root binary or a sub-binary. -/
theorem bitstring_cases {h : HeapView} {w : BitVec 64} {s : BitSlice}
    (r : FullRepr h w (.bitstring s)) :
    (∃ p, p % 8 = 0 ∧ p < 2 ^ 64 ∧ w.toNat = p + 2 ∧ BinRoot h p s) ∨
    (∃ p size off : Nat, ∃ root : BitSlice, p % 8 = 0 ∧ p < 2 ^ 64 ∧ w.toNat = p + 2 ∧
      size < 2 ^ 64 ∧ off < 2 ^ 62 ∧ h.stable p = some (makeHeader hdrSubBin 3) ∧
      h.stable (p + 8) = some (UInt64.ofNat size) ∧ h.stable (p + 16) = some (UInt64.ofNat off) ∧
      root.extract off size = some s) := by
  cases r with
  | legacy hr hc =>
    obtain ⟨old, ro, e⟩ := hr
    generalize wordU w = u at ro
    cases ro <;> simp [FullVal.ofVal] at e
  | binary al lt b => exact .inl ⟨_, al, lt, bv_ptr_toNat al lt (by decide), b⟩
  | subBinary al lt _ _ hsz hoff h0 h8 h16 _ _ hext =>
    exact .inr ⟨_, _, _, _, al, lt, bv_ptr_toNat al lt (by decide), hsz, hoff, h0, h8, h16, hext⟩
  | entity _ _ e => cases e

/-- The subtag a boxed representation's header carries, with the value's kind. -/
theorem boxed_st {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v)
    (hb : w.toNat % 4 = 2) {hd : UInt64} (hh : h.stable (w - 2#64).toNat = some hd) :
    BoxedKind (hd.toNat &&& 60) v := by
  rcases classify r with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ |
    ⟨_, st, ar, har, hd', kind⟩ | ⟨_, _, _, _, e⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  rotate_left
  · omega
  · rw [hh] at hd'
    cases hd'
    have hst : st < 64 ∧ st &&& 60 = st := by
      rcases kind with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨rfl, _⟩ | ⟨hs, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩
      · decide
      · decide
      · rcases hs with rfl | rfl <;> decide
      · rcases hs with rfl | rfl | rfl <;> decide
      · rcases hs with rfl | rfl <;> decide
      · decide
      · rcases hs with rfl | rfl | rfl <;> decide
      · decide
      · decide
    have := (hdr_iff hh hst.1 har hst.2 ((makeHeader st ar).toNat &&& 60)).1 ⟨_, hh, rfl⟩
    rw [this]; exact kind

/-- The header a represented bitstring's subtag names, read from its root or sub-binary. -/
theorem header_of {h : HeapView} {w : BitVec 64} {p st ar : Nat} (hw : w.toNat = p + 2)
    (hp : h.stable p = some (makeHeader st ar)) (hst : st < 64) (har : ar < 2 ^ 58)
    (h60 : st &&& 60 = st) {hd : UInt64} (hh : h.stable (w - 2#64).toNat = some hd) :
    hd.toNat &&& 60 = st := by
  rw [sub2_toNat hw] at hh
  exact (hdr_iff hp hst har h60 _).1 ⟨hd, hh, rfl⟩

/-! ## The five facts -/

/-- **(1)** A word that is not boxed represents no bitstring. -/
theorem binary_not_boxed {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v)
    (hb : w.toNat % 4 ≠ 2) (s : BitSlice) : v ≠ .bitstring s := by
  rintro rfl
  rcases bitstring_cases r with ⟨_, _, _, e, _⟩ | ⟨_, _, _, _, _, _, e, _⟩ <;> omega

/-- The root binary's header at `p`, read through `HDR_SUBTAG_MASK`. -/
theorem root_subtag {h : HeapView} {w : BitVec 64} {p : Nat} {s : BitSlice} (hw : w.toNat = p + 2)
    (b : BinRoot h p s) {hd : UInt64} (hh : h.stable (w - 2#64).toNat = some hd) :
    hd.toNat &&& 60 = hdrHeapBin ∨ hd.toNat &&& 60 = hdrRefcBin := by
  obtain ⟨st, ar, hst, har, hp⟩ := b.hdr
  rcases hst with rfl | rfl
  · exact .inl (header_of hw hp (by decide) har (by decide) hh)
  · exact .inr (header_of hw hp (by decide) har (by decide) hh)

/-- **(2)** Subtag `REFC_BIN`: a bitstring whose length is a multiple of 8 (a binary). -/
theorem binary_refc {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v)
    (hb : w.toNat % 4 = 2) {hd : UInt64} (hh : h.stable (w - 2#64).toNat = some hd)
    (hs : hd.toNat &&& 60 = hdrRefcBin) : ∃ s, v = .bitstring s ∧ s.bits.length % 8 = 0 := by
  have kind := boxed_st r hb hh
  rw [hs] at kind
  rcases kind with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, s, rfl⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ |
    ⟨e, _⟩
  all_goals try simp [hdrRefcBin, hdrTuple, hdrFloat, hdrBignumPos, hdrBignumNeg, hdrFun, hdrExport,
    hdrMap, hdrRef, hdrResourceBin, hdrExtRef, hdrExtPid, hdrExtPort] at e
  · refine ⟨s, rfl, ?_⟩
    rcases bitstring_cases r with ⟨p, _, _, hw, b⟩ | ⟨p, _, _, _, _, _, hw, _, _, h0, _, _, _⟩
    · cases b with
      | heap _ _ hp =>
        have := header_of hw hp (by decide) (by omega) (by decide) hh
        rw [hs] at this; simp [hdrRefcBin, hdrHeapBin] at this
      | refc => rw [ofBytes_length]; omega
    · have := header_of hw h0 (by decide) (by decide) (by decide) hh
      rw [hs] at this; simp [hdrRefcBin, hdrSubBin] at this

/-- **(3)** Subtag `HEAP_BIN`: a bitstring of `[w + 6]` bits. -/
theorem binary_heap {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v)
    (hb : w.toNat % 4 = 2) {hd : UInt64} (hh : h.stable (w - 2#64).toNat = some hd)
    (hs : hd.toNat &&& 60 = hdrHeapBin) :
    ∃ s, v = .bitstring s ∧ h.stable (w.toNat + 6) = some (UInt64.ofNat s.bits.length) := by
  have kind := boxed_st r hb hh
  rw [hs] at kind
  rcases kind with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, s, rfl⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ |
    ⟨e, _⟩
  all_goals try simp [hdrHeapBin, hdrTuple, hdrFloat, hdrBignumPos, hdrBignumNeg, hdrFun, hdrExport,
    hdrMap, hdrRef, hdrResourceBin, hdrExtRef, hdrExtPid, hdrExtPort] at e
  · refine ⟨s, rfl, ?_⟩
    rcases bitstring_cases r with ⟨p, _, _, hw, b⟩ | ⟨p, _, _, _, _, _, hw, _, _, h0, _, _, _⟩
    · cases b with
      | @heap bits ws hl hbits _ h8 _ =>
        rw [hw, show p + 2 + 6 = p + 8 by omega, h8]
        simp only [List.length_take, ofBytes_length, wordsBytes_length]
        congr 2; omega
      | refc _ _ hp =>
        have := header_of hw hp (by decide) (by decide) (by decide) hh
        rw [hs] at this; simp [hdrRefcBin, hdrHeapBin] at this
    · have := header_of hw h0 (by decide) (by decide) (by decide) hh
      rw [hs] at this; simp [hdrHeapBin, hdrSubBin] at this

/-- **(4)** Subtag `SUB_BIN`: a bitstring of `[w + 6]` bits, and the match-context flag (bit 62
of `[w + 14]`) is clear. -/
theorem binary_sub {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v)
    (hb : w.toNat % 4 = 2) {hd : UInt64} (hh : h.stable (w - 2#64).toNat = some hd)
    (hs : hd.toNat &&& 60 = hdrSubBin) :
    ∃ s, v = .bitstring s ∧
      (∃ x : UInt64, h.stable (w.toNat + 14) = some x ∧ (x.toNat >>> 62) % 2 = 0) ∧
      h.stable (w.toNat + 6) = some (UInt64.ofNat s.bits.length) := by
  have kind := boxed_st r hb hh
  rw [hs] at kind
  rcases kind with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, s, rfl⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ |
    ⟨e, _⟩
  all_goals try simp [hdrSubBin, hdrTuple, hdrFloat, hdrBignumPos, hdrBignumNeg, hdrFun, hdrExport,
    hdrMap, hdrRef, hdrResourceBin, hdrExtRef, hdrExtPid, hdrExtPort] at e
  · refine ⟨s, rfl, ?_⟩
    rcases bitstring_cases r with ⟨p, _, _, hw, b⟩ |
      ⟨p, size, off, root, _, _, hw, hsz, hoff, _, h8, h16, hext⟩
    · rcases root_subtag hw b hh with e | e <;> rw [e] at hs <;> simp [hdrSubBin, hdrHeapBin, hdrRefcBin] at hs
    · refine ⟨⟨UInt64.ofNat off, ?_, ?_⟩, ?_⟩
      · rw [hw, show p + 2 + 14 = p + 16 by omega]; exact h16
      · rw [ofNat_toNat (by omega)]; exact shr62 off hoff
      · rw [hw, show p + 2 + 6 = p + 8 by omega, h8, BitSlice.extract_length hext]

/-- **(4′)** Subtag `SUB_BIN` with the match-context flag set: no `FullRepr` word at all (a match
context, not a term). -/
theorem binary_sub_flag_set {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v)
    (hb : w.toNat % 4 = 2) {hd : UInt64} (hh : h.stable (w - 2#64).toNat = some hd)
    (hs : hd.toNat &&& 60 = hdrSubBin) {x : UInt64} (hx : h.stable (w.toNat + 14) = some x)
    (hf : (x.toNat >>> 62) % 2 = 1) : False := by
  obtain ⟨_, _, ⟨y, hy, hc⟩, _⟩ := binary_sub r hb hh hs
  rw [hx] at hy; cases hy
  omega

/-- **(5)** Any other subtag: no bitstring. -/
theorem binary_other {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v)
    (hb : w.toNat % 4 = 2) {hd : UInt64} (hh : h.stable (w - 2#64).toNat = some hd)
    (hs : hd.toNat &&& 60 ≠ hdrRefcBin ∧ hd.toNat &&& 60 ≠ hdrHeapBin ∧ hd.toNat &&& 60 ≠ hdrSubBin)
    (s : BitSlice) : v ≠ .bitstring s := by
  rintro rfl
  rcases boxed_st r hb hh with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨e, _⟩ | ⟨_, _, _, e⟩ |
    ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩
  all_goals try (cases e; done)
  · rcases e with e | e | e
    · exact hs.1 e
    · exact hs.2.1 e
    · exact hs.2.2 e

end BeamcProofs.Sim.ReprRules.BinaryShape
