/-
**Heap allocation and `FullRepr`** (B3, coverage group C, route-agnostic part; lead 12-11 12:52).

What any checker of inline heap construction (`HeapCheck` + `MakeTuple` / `MakeCons`, per-class
templates or a symbolic checker alike) needs from the representation, for an arbitrary list of
written words:

* `WordsAt m a ws`: the words `ws` are stored in consecutive 8-byte words of `m` from `a`.
* `RefinesElems.of_wordsAt`: stored words that each represent a value represent the list.
* `FullRepr.alloc_tuple` / `FullRepr.alloc_cons`: a new object (header and fields, or two cells)
  stored in the grown view `h'`, whose fields represent values in the old view `h ≤ h'`,
  represents the tuple / cons of those values at the tagged pointer.
* `FullRepr.tuple_fields` / `FullRepr.cons_cells`: the converse, what a field read
  (`TupleGet`, `ConsHead` / `ConsTail`) needs: the pointer, the stored words and their values.
* `heapView_le_bump`: moving the heap register up over words the off-heap part and the literal
  area do not claim (the young-generation separation) only grows the heap view, so every value
  represented before the bump is still represented (`FullRepr.mono`).

Together with `MachEv.heapView_write_outside` (stores at or above the heap register leave the
view unchanged) this is the whole heap obligation of an allocation sequence: store the words at
`hp + 8k`, bump `hp`, and the new pointer represents the new term while every old one keeps its.
-/
import BeamcProofs.Sim.FullReprFacts

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open BeamcProofs BeamcProofs.Spec

/-- Stored words that each represent a value represent the list of values. -/
theorem RefinesElems.of_wordsAt {m : Mem} :
    ∀ {a : Nat} {ws : List UInt64} {es : List Val}, WordsAt m a ws →
      List.Forall₂ (RefinesVal m) ws es → RefinesElems m a es
  | _, [], [], _, .nil => .nil
  | _, _ :: _, _ :: _, ⟨hw, hs⟩, .cons r rs => .cons hw r (RefinesElems.of_wordsAt hs rs)

/-- Legacy representations of a list of values, each in the old view, collected as one list of
legacy values. -/
theorem legacy_list {m : Mem} :
    ∀ {ws : List UInt64} {vs : List FullVal}, List.Forall₂ (RefinesLegacyWord m) ws vs →
      ∃ olds : List Val, List.Forall₂ (RefinesVal m) ws olds ∧ FullVal.ofVals olds = vs
  | [], [], .nil => ⟨[], .nil, rfl⟩
  | _ :: _, _ :: _, .cons ⟨old, r, e⟩ rs => by
    obtain ⟨olds, ro, eo⟩ := legacy_list rs
    exact ⟨old :: olds, .cons r ro, by simp only [FullVal.ofVals, e, eo]⟩

theorem wordU_ofNat_small {n : Nat} (h : n < 2 ^ 64) : wordU (BitVec.ofNat 64 n) = UInt64.ofNat n := by
  unfold wordU
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- **A new tuple.** Its header and fields are stored from the 8-aligned address `p` in the
grown view `h'`; each field word represents its value in the old view `h ≤ h'`. Then the boxed
pointer `p + 2` represents the tuple in `h'`. -/
theorem FullRepr.alloc_tuple {h h' : HeapView} (le : h.Le h') {p : Nat} (al : p % 8 = 0)
    (lt : p < 2 ^ 64) {ws : List UInt64} {vs : List FullVal} (len : ws.length < 2 ^ 58)
    (obj : WordsAt h'.stable p (makeHeader hdrTuple ws.length :: ws))
    (fields : List.Forall₂ (RefinesLegacyWord h.stable) ws vs) :
    FullRepr h' (BitVec.ofNat 64 (p + 2)) (.tuple vs) := by
  obtain ⟨olds, ro, eo⟩ := legacy_list fields
  have hlen : olds.length = ws.length := ro.length_eq.symm
  have ro' : List.Forall₂ (RefinesVal h'.stable) ws olds := List.Forall₂.imp (fun _ _ r => RefinesVal.mono le.1 r) ro
  have elems := RefinesElems.of_wordsAt obj.2 ro'
  have hdr : h'.stable p = some (makeHeader hdrTuple olds.length) := by rw [hlen]; exact obj.1
  have rv := RefinesVal.tuple al lt (by rw [hlen]; exact len) hdr elems
  refine FullRepr.of_legacy ⟨.tuple olds, ?_, ?_⟩
  · rw [wordU_ofNat_small (by omega)]; exact rv
  · simp only [FullVal.ofVal, eo]

/-- **A new cons cell.** Head and tail words stored at the 8-aligned address `p` of the grown
view `h'`, each representing its value in the old view `h ≤ h'`: the list pointer `p + 1`
represents the cons in `h'`. -/
theorem FullRepr.alloc_cons {h h' : HeapView} (le : h.Le h') {p : Nat} (al : p % 8 = 0)
    (lt : p < 2 ^ 64) {hw tw : UInt64} {hv tv : FullVal}
    (obj : WordsAt h'.stable p [hw, tw])
    (head : RefinesLegacyWord h.stable hw hv) (tail : RefinesLegacyWord h.stable tw tv) :
    FullRepr h' (BitVec.ofNat 64 (p + 1)) (.cons hv tv) := by
  obtain ⟨ho, rh, rfl⟩ := head
  obtain ⟨tl, rt, rfl⟩ := tail
  have rv := RefinesVal.cons al lt obj.1 obj.2.1 (RefinesVal.mono le.1 rh) (RefinesVal.mono le.1 rt)
  refine FullRepr.of_legacy ⟨.cons ho tl, ?_, by simp only [FullVal.ofVal]⟩
  rw [wordU_ofNat_small (by omega)]; exact rv

/-- **A new cons cell, any children.** As `alloc_cons`, the head and tail representing any
values (a binary or sub-binary included). -/
theorem FullRepr.alloc_cons_any {h h' : HeapView} (le : h.Le h') {p : Nat} (al : p % 8 = 0)
    (lt : p < 2 ^ 64) {hw tw : UInt64} {hv tv : FullVal}
    (obj : WordsAt h'.stable p [hw, tw])
    (head : FullRepr h (BitVec.ofNat 64 hw.toNat) hv)
    (tail : FullRepr h (BitVec.ofNat 64 tw.toNat) tv) :
    FullRepr h' (BitVec.ofNat 64 (p + 1)) (.cons hv tv) :=
  .cons al lt obj.1 obj.2.1 (head.mono le) (tail.mono le)

/-- Consecutive stored words, each representing its value, are an element list. -/
theorem FullReprElems.of_wordsAt {h : HeapView} :
    ∀ {a : Nat} {ws : List UInt64} {vs : List FullVal}, WordsAt h.stable a ws →
      List.Forall₂ (fun w v => FullRepr h (BitVec.ofNat 64 w.toNat) v) ws vs →
      FullReprElems h a vs
  | _, [], [], _, .nil => .nil
  | _, _ :: _, _ :: _, ⟨hw, hws⟩, .cons r rs => .cons hw r (FullReprElems.of_wordsAt hws rs)

/-- **A new tuple, any fields.** As `alloc_tuple`, the fields representing any values. -/
theorem FullRepr.alloc_tuple_any {h h' : HeapView} (le : h.Le h') {p : Nat} (al : p % 8 = 0)
    (lt : p < 2 ^ 64) {ws : List UInt64} {vs : List FullVal} (len : vs.length < 2 ^ 58)
    (obj : WordsAt h'.stable p (makeHeader hdrTuple vs.length :: ws))
    (fields : List.Forall₂ (fun w v => FullRepr h (BitVec.ofNat 64 w.toNat) v) ws vs) :
    FullRepr h' (BitVec.ofNat 64 (p + 2)) (.tuple vs) :=
  .tuple al lt len obj.1 (FullReprElems.of_wordsAt obj.2 (List.Forall₂.imp (fun _ _ r => r.mono le) fields))

/-- **A new heap binary.** `[hdr(HDR_HEAP_BIN, 1 + n)][bit size][n data words]` stored from the
8-aligned address `p` of `h'`: the boxed pointer `p + 2` represents the first `bits` bits of the
data bytes. -/
theorem FullRepr.alloc_heapBin {h' : HeapView} {p : Nat} (al : p % 8 = 0) (lt : p < 2 ^ 64)
    {bits : Nat} {ws : List UInt64} (len : ws.length < 2 ^ 57) (bl : bits ≤ 64 * ws.length)
    (obj : WordsAt h'.stable p
      (makeHeader hdrHeapBin (ws.length + 1) :: UInt64.ofNat bits :: ws)) :
    FullRepr h' (BitVec.ofNat 64 (p + 2))
      (.bitstring ⟨(BitSlice.ofBytes (wordsBytes ws)).bits.take bits⟩) :=
  .binary al lt (.heap len bl obj.1 obj.2.1 obj.2.2)

/-- **A new sub-binary.** `[hdr(HDR_SUB_BIN, 3)][size][off][orig]` stored from the 8-aligned
address `p` of the grown view `h'`, `orig` the boxed pointer of a root binary of the old view
`h ≤ h'`: the boxed pointer `p + 2` represents the `size` bits of the root from bit `off`. -/
theorem FullRepr.alloc_subBin {h h' : HeapView} (le : h.Le h') {p q size off : Nat}
    (al : p % 8 = 0) (lt : p < 2 ^ 64) (ql : q % 8 = 0) (qt : q < 2 ^ 64) (sz : size < 2 ^ 64)
    (of : off < 2 ^ 62) {root s : BitSlice}
    (obj : WordsAt h'.stable p [makeHeader hdrSubBin 3, UInt64.ofNat size, UInt64.ofNat off,
      UInt64.ofNat (q + 2)])
    (b : BinRoot h q root) (ex : root.extract off size = some s) :
    FullRepr h' (BitVec.ofNat 64 (p + 2)) (.bitstring s) :=
  .subBinary al lt ql qt sz of obj.1 obj.2.1 obj.2.2.1 obj.2.2.2.1 (b.mono le) ex

/-! ## Field reads -/

/-- Stored words of a list representation. -/
theorem RefinesElems.wordsAt {m : Mem} :
    ∀ {a : Nat} {es : List Val}, RefinesElems m a es →
      ∃ ws : List UInt64, WordsAt m a ws ∧ List.Forall₂ (RefinesVal m) ws es
  | _, [], .nil => ⟨[], trivial, .nil⟩
  | _, _ :: _, .cons hw r rs => by
    obtain ⟨ws, hws, rws⟩ := RefinesElems.wordsAt rs
    exact ⟨_ :: ws, ⟨hw, hws⟩, .cons r rws⟩

theorem legacy_of_list {m : Mem} :
    ∀ {ws : List UInt64} {es : List Val}, List.Forall₂ (RefinesVal m) ws es →
      List.Forall₂ (RefinesLegacyWord m) ws (FullVal.ofVals es)
  | [], [], .nil => by simp only [FullVal.ofVals]; exact .nil
  | _ :: _, _ :: _, .cons r rs => by
    simp only [FullVal.ofVals]; exact .cons ⟨_, r, rfl⟩ (legacy_of_list rs)

/-- The `i`-th stored word. -/
theorem WordsAt.get {m : Mem} :
    ∀ {a : Nat} {ws : List UInt64} (i : Nat) (h : i < ws.length), WordsAt m a ws →
      m (a + 8 * i) = some ws[i]
  | _, _ :: _, 0, _, ⟨hw, _⟩ => by simpa using hw
  | a, _ :: ws, i + 1, h, ⟨_, hs⟩ => by
    have := WordsAt.get (a := a + 8) (ws := ws) i (by simp at h; omega) hs
    rw [show a + 8 * (i + 1) = a + 8 + 8 * i by omega]
    simpa using this

theorem word_toNat_of_wordU {w : BitVec 64} {n : Nat} (h : wordU w = UInt64.ofNat n)
    (lt : n < 2 ^ 64) : w.toNat = n := by
  have := congrArg UInt64.toNat h
  unfold wordU at this
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at this
  rw [Nat.mod_eq_of_lt w.isLt, Nat.mod_eq_of_lt lt] at this
  exact this

theorem ofVals_length : ∀ es : List Val, (FullVal.ofVals es).length = es.length
  | [] => by simp [FullVal.ofVals]
  | _ :: es => by simp [FullVal.ofVals, ofVals_length es]

/-- Stored words of an element list. -/
theorem FullReprElems.wordsAt {h : HeapView} :
    ∀ {a : Nat} {es : List FullVal}, FullReprElems h a es →
      ∃ ws : List UInt64, WordsAt h.stable a ws ∧
        List.Forall₂ (fun w v => FullRepr h (BitVec.ofNat 64 w.toNat) v) ws es
  | _, [], .nil => ⟨[], trivial, .nil⟩
  | _, _ :: _, .cons hw r rs => by
    obtain ⟨ws, hws, rws⟩ := FullReprElems.wordsAt rs
    exact ⟨_ :: ws, ⟨hw, hws⟩, .cons r rws⟩

/-- **Reading a tuple.** A word representing a tuple is the boxed pointer `p + 2` to an
8-aligned header with the tuple's arity, followed by field words that represent the elements
(in the same view): the converse of `FullRepr.alloc_tuple_any`, what `TupleGet` reads
(`Load dst, [w + 8 (i + 1) - 2]`). -/
theorem FullRepr.tuple_fields {h : HeapView} {w : BitVec 64} {vs : List FullVal}
    (r : FullRepr h w (.tuple vs)) :
    ∃ p ws, p % 8 = 0 ∧ p < 2 ^ 64 ∧ w.toNat = p + 2 ∧ ws.length = vs.length ∧
      h.stable p = some (makeHeader hdrTuple vs.length) ∧ WordsAt h.stable (p + 8) ws ∧
      List.Forall₂ (fun w v => FullRepr h (BitVec.ofNat 64 w.toNat) v) ws vs := by
  cases r with
  | legacy _ hc => simp [isCell] at hc
  | tuple al lt _ hd els =>
    obtain ⟨ws, hws, rws⟩ := FullReprElems.wordsAt els
    exact ⟨_, ws, al, lt, bv_ptr_toNat al lt (by decide), rws.length_eq, hd, hws, rws⟩
  | entity _ _ e => cases e

/-- **Reading a cons cell.** A word representing a cons is the list pointer `p + 1` to an
8-aligned cell whose two words represent the head and the tail (`ConsHead` / `ConsTail`). -/
theorem FullRepr.cons_cells {h : HeapView} {w : BitVec 64} {hv tv : FullVal}
    (r : FullRepr h w (.cons hv tv)) :
    ∃ p hw tw, p % 8 = 0 ∧ p < 2 ^ 64 ∧ w.toNat = p + 1 ∧ WordsAt h.stable p [hw, tw] ∧
      FullRepr h (BitVec.ofNat 64 hw.toNat) hv ∧ FullRepr h (BitVec.ofNat 64 tw.toNat) tv := by
  cases r with
  | legacy _ hc => simp [isCell] at hc
  | cons al lt hh ht rh rt =>
    exact ⟨_, _, _, al, lt, bv_ptr_toNat al lt (by decide), ⟨hh, ht, trivial⟩, rh, rt⟩
  | entity _ _ e => cases e

namespace MachEv

variable {W : Type}

/-- **Bumping the heap register** from `hp` to `hp' ≥ hp`, with the memory, the process part and
the young base unchanged on what the old view read, over words the off-heap part and the literal
area leave unclaimed (`fresh`, the young-generation separation): the heap view only grows. -/
theorem heapView_le_bump {arch : Arch} {prog : Prog} {s s' : State W}
    (mem : s'.m.mem = s.m.mem) (proc : s'.proc = s.proc)
    (up : (s.m.regs arch.heapReg).toNat ≤ (s'.m.regs arch.heapReg).toNat)
    (fresh : ∀ a, (s.m.regs arch.heapReg).toNat < a + 8 → a + 8 ≤ (s'.m.regs arch.heapReg).toNat →
      s.proc.youngLo.toNat ≤ a → (s.proc.off a).orElse (fun _ => prog.literals a) = none) :
    (heapView arch prog s).Le (heapView arch prog s') := by
  refine ⟨fun a x hx => ?_, fun a bs hb => ⟨bs, by simpa [heapView, proc] using hb, List.prefix_refl bs⟩, rfl⟩
  unfold heapView at hx ⊢
  simp only at hx ⊢
  rw [mem, proc]
  by_cases hc : s.proc.ctxAddrs a = true
  · simp [hc] at hx
  · have hcf : s.proc.ctxAddrs a = false := Bool.eq_false_iff.mpr hc
    rw [if_neg hc] at hx ⊢
    by_cases hin : s.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (s.m.regs arch.heapReg).toNat
    · rw [if_pos hin] at hx
      rw [if_pos ⟨hin.1, by omega⟩]
      exact hx
    · rw [if_neg hin] at hx
      by_cases hin' : s.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (s'.m.regs arch.heapReg).toNat
      · have := fresh a (by omega) hin'.2 hin'.1
        rw [this] at hx
        exact absurd hx (by simp)
      · rw [if_neg hin']
        exact hx

end MachEv

end BeamcProofs.Sim
