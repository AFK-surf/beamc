/-
**Heap allocation and `FullRepr`** (B3, coverage group C, route-agnostic part; lead 12-11 12:52).

What any checker of inline heap construction (`HeapCheck` + `MakeTuple` / `MakeCons`, per-class
templates or a symbolic checker alike) needs from the representation, for an arbitrary list of
written words:

* `WordsAt m a ws`: the words `ws` are stored in consecutive 8-byte words of `m` from `a`.
* `RefinesElems.of_wordsAt`: stored words that each represent a value represent the list.
* `FullRepr.alloc_tuple` / `FullRepr.alloc_cons`: a new object (header and fields, or two cells)
  stored in the grown view `h'`, whose fields represent values in the old view `h ≤ h'`,
  represents the tuple / cons of those values at the tagged pointer. `FullRepr.alloc_flat`: the
  same for a flatmap (key and value arrays).
* `FullRepr.tuple_fields` / `FullRepr.cons_cells`: the converse, what a field read
  (`TupleGet`, `ConsHead` / `ConsTail`) needs: the pointer, the stored words and their values.
* `FullRepr.flat_fields`: a map whose meta word is a flatmap meta has its key and value arrays at
  `p + 16` and `p + 16 + 8n`, whose pairs are its bindings.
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

/-- `x` stored as a word represents `v`: the field form of `FullRepr`. -/
abbrev WordRepr (h : HeapView) (x : UInt64) (v : FullVal) : Prop :=
  FullRepr h (BitVec.ofNat 64 x.toNat) v

theorem WordRepr.of_legacy {h : HeapView} {x : UInt64} {v : FullVal}
    (r : RefinesLegacyWord h.stable x v) : WordRepr h x v :=
  .legacy (by rw [wordU_ofNat_toNat]; exact r)

/-- Stored words that each represent a value represent the list of values. -/
theorem ElemsRepr.of_wordsAt {h : HeapView} :
    ∀ {a : Nat} {ws : List UInt64} {es : List FullVal}, WordsAt h.stable a ws →
      List.Forall₂ (WordRepr h) ws es → ElemsRepr h a es
  | _, [], [], _, .nil => .nil
  | _, _ :: _, _ :: _, ⟨hw, hs⟩, .cons r rs => .cons hw r (ElemsRepr.of_wordsAt hs rs)

/-- **A new tuple.** Its header and fields are stored from the 8-aligned address `p` in the
grown view `h'`; each field word represents its value (of any kind) in the old view `h ≤ h'`.
Then the boxed pointer `p + 2` represents the tuple in `h'`. -/
theorem FullRepr.alloc_tuple {h h' : HeapView} (le : h.Le h') {p : Nat} (al : p % 8 = 0)
    (lt : p < 2 ^ 64) {ws : List UInt64} {vs : List FullVal} (len : ws.length < 2 ^ 58)
    (obj : WordsAt h'.stable p (makeHeader hdrTuple ws.length :: ws))
    (fields : List.Forall₂ (WordRepr h) ws vs) :
    FullRepr h' (BitVec.ofNat 64 (p + 2)) (.tuple vs) := by
  have hlen : ws.length = vs.length := fields.length_eq
  refine .tuple al lt (by rw [← hlen]; exact len) (by rw [← hlen]; exact obj.1)
    (ElemsRepr.of_wordsAt obj.2 (fields.imp fun _ _ r => FullRepr.mono le r))

/-- **A new cons cell.** Head and tail words stored at the 8-aligned address `p` of the grown
view `h'`, each representing its value in the old view `h ≤ h'`: the list pointer `p + 1`
represents the cons in `h'`. -/
theorem FullRepr.alloc_cons {h h' : HeapView} (le : h.Le h') {p : Nat} (al : p % 8 = 0)
    (lt : p < 2 ^ 64) {hw tw : UInt64} {hv tv : FullVal}
    (obj : WordsAt h'.stable p [hw, tw])
    (head : WordRepr h hw hv) (tail : WordRepr h tw tv) :
    FullRepr h' (BitVec.ofNat 64 (p + 1)) (.cons hv tv) :=
  .cons al lt obj.1 obj.2.1 (head.mono le) (tail.mono le)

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

/-- **A new flatmap.** `[hdr(MAP, 1 + 2n)][meta n<<2|FLAT][k0 .. k(n-1)][v0 .. v(n-1)]` stored
from the 8-aligned address `p` of the grown view `h'`, `n ≤ 32` (`FLAT_MAX`), each key and value word
representing its value in the old view `h ≤ h'`: the boxed pointer `p + 2` represents the map whose
bindings, in canonical order, are the stored pairs. -/
theorem FullRepr.alloc_flat {h h' : HeapView} (le : h.Le h') {p n : Nat} (al : p % 8 = 0)
    (lt : p < 2 ^ 64) (nl : n ≤ 32) {kws vws : List UInt64} {ks vs : List FullVal}
    {es : List (FullVal × FullVal)} (kl : kws.length = n) (vl : vws.length = n)
    (hd : h'.stable p = some (makeHeader hdrMap (1 + 2 * n)))
    (hm : h'.stable (p + 8) = some (mapMeta n 0))
    (kw : WordsAt h'.stable (p + 16) kws) (vw : WordsAt h'.stable (p + 16 + 8 * n) vws)
    (keys : List.Forall₂ (WordRepr h) kws ks) (vals : List.Forall₂ (WordRepr h) vws vs)
    (asc : FullVal.KeysAsc es) (mem : ∀ kv, kv ∈ es ↔ kv ∈ ks.zip vs) (len : n = es.length) :
    FullRepr h' (BitVec.ofNat 64 (p + 2)) (.map es) :=
  .flat al lt nl (by rw [← keys.length_eq]; exact kl) (by rw [← vals.length_eq]; exact vl) hd hm
    (ElemsRepr.of_wordsAt kw (keys.imp fun _ _ r => FullRepr.mono le r))
    (ElemsRepr.of_wordsAt vw (vals.imp fun _ _ r => FullRepr.mono le r)) asc mem len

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

/-- Stored words of an element representation. -/
theorem ElemsRepr.wordsAt {h : HeapView} :
    ∀ {a : Nat} {es : List FullVal}, ElemsRepr h a es →
      ∃ ws : List UInt64, WordsAt h.stable a ws ∧ List.Forall₂ (WordRepr h) ws es
  | _, [], .nil => ⟨[], trivial, .nil⟩
  | _, _ :: _, .cons hw r rs => by
    obtain ⟨ws, hws, rws⟩ := ElemsRepr.wordsAt rs
    exact ⟨_ :: ws, ⟨hw, hws⟩, .cons r rws⟩

/-- **Reading a tuple.** A word representing a tuple is the boxed pointer `p + 2` to an
8-aligned header with the tuple's arity, followed by field words that represent the elements
(in the same view): the converse of `FullRepr.alloc_tuple`, what `TupleGet` reads
(`Load dst, [w + 8 (i + 1) - 2]`). -/
theorem FullRepr.tuple_fields {h : HeapView} {w : BitVec 64} {vs : List FullVal}
    (r : FullRepr h w (.tuple vs)) :
    ∃ p ws, p % 8 = 0 ∧ p < 2 ^ 64 ∧ w.toNat = p + 2 ∧ ws.length = vs.length ∧
      h.stable p = some (makeHeader hdrTuple vs.length) ∧ WordsAt h.stable (p + 8) ws ∧
      List.Forall₂ (WordRepr h) ws vs := by
  cases r with
  | legacy r =>
    obtain ⟨old, rv, eq⟩ := r
    cases old with
    | tuple es =>
      simp only [FullVal.ofVal, FullVal.tuple.injEq] at eq
      subst eq
      generalize hu : wordU w = u at rv
      cases rv with
      | tuple al lt len hdr elems =>
        obtain ⟨ws, hws, rws⟩ := RefinesElems.wordsAt elems
        have hl : ws.length = es.length := rws.length_eq
        have hlv : (FullVal.ofVals es).length = es.length := ofVals_length es
        refine ⟨_, ws, al, lt, word_toNat_of_wordU hu (by omega), by rw [hl, hlv], ?_, hws,
          (legacy_of_list rws).imp fun _ _ r => WordRepr.of_legacy r⟩
        rw [hlv]; exact hdr
    | _ => simp [FullVal.ofVal] at eq
  | tuple al lt len hdr elems =>
    obtain ⟨ws, hws, rws⟩ := ElemsRepr.wordsAt elems
    exact ⟨_, ws, al, lt, bv_ptr_toNat al lt (by decide), rws.length_eq, hdr, hws, rws⟩

/-- **Reading a cons cell.** A word representing a cons is the list pointer `p + 1` to an
8-aligned cell whose two words represent the head and the tail (`ConsHead` / `ConsTail`). -/
theorem FullRepr.cons_cells {h : HeapView} {w : BitVec 64} {hv tv : FullVal}
    (r : FullRepr h w (.cons hv tv)) :
    ∃ p hw tw, p % 8 = 0 ∧ p < 2 ^ 64 ∧ w.toNat = p + 1 ∧ WordsAt h.stable p [hw, tw] ∧
      WordRepr h hw hv ∧ WordRepr h tw tv := by
  cases r with
  | legacy r =>
    obtain ⟨old, rv, eq⟩ := r
    cases old with
    | cons ho tl =>
      simp only [FullVal.ofVal, FullVal.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      generalize hu : wordU w = u at rv
      cases rv with
      | cons al lt hh ht rh rt =>
        exact ⟨_, _, _, al, lt, word_toNat_of_wordU hu (by omega), ⟨hh, ht, trivial⟩,
          WordRepr.of_legacy ⟨_, rh, rfl⟩, WordRepr.of_legacy ⟨_, rt, rfl⟩⟩
    | _ => simp [FullVal.ofVal] at eq
  | cons al lt hh ht rh rt =>
    exact ⟨_, _, _, al, lt, bv_ptr_toNat al lt (by decide), ⟨hh, ht, trivial⟩, rh, rt⟩

/-- **Reading a flatmap.** A map at `p` whose meta word is a flatmap meta for `n` keys: its key
and value arrays, of length `n ≤ 32`, from `p + 16` and `p + 16 + 8n`, whose pairs are its
bindings. -/
theorem FullRepr.flat_fields {h : HeapView} {p n : Nat} {es : List (FullVal × FullVal)}
    (al : p % 8 = 0) (lt : p < 2 ^ 64) (hn : n < 2 ^ 32)
    (r : FullRepr h (BitVec.ofNat 64 (p + 2)) (.map es))
    (hm : h.stable (p + 8) = some (mapMeta n 0)) :
    ∃ ks vs, n ≤ 32 ∧ ks.length = n ∧ vs.length = n ∧ ElemsRepr h (p + 16) ks ∧
      ElemsRepr h (p + 16 + 8 * n) vs ∧ (∀ kv, kv ∈ es ↔ kv ∈ ks.zip vs) ∧ n = es.length := by
  generalize hw : BitVec.ofNat 64 (p + 2) = w at r
  generalize hv : FullVal.map es = v at r
  cases r with
  | legacy r =>
    obtain ⟨old, rv, rfl⟩ := r
    cases old <;> simp [FullVal.ofVal] at hv
    generalize wordU w = u at rv
    cases rv
  | binary | subBinary | cons | tuple => cases hv
  | flat al' lt' nl kl vl _ hm' ks vs _ mem len =>
    cases hv
    obtain rfl := bv_ptr_inj al' lt' al lt (by decide) hw.symm
    obtain rfl := mapMeta_inj (by omega) hn (by decide) (some_eq_of hm' hm)
    exact ⟨_, _, nl, kl, vl, ks, vs, mem, len⟩
  | hamt al' lt' bl' _ _ _ hm' =>
    obtain rfl := bv_ptr_inj al' lt' al lt (by decide) hw.symm
    have := mapMeta_kind bl' hn (by decide) (by decide) (some_eq_of hm' hm)
    omega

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
  refine ⟨fun a x hx => ?_, fun a bs hb => ⟨bs, by simpa [heapView, proc] using hb, List.prefix_refl bs⟩,
    by simp [heapView]⟩
  unfold heapView at hx ⊢
  simp only at hx ⊢
  rw [mem, proc]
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
