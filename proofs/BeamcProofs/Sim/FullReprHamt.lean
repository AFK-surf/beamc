/-
**Reading a HAMT map** (E4b): what `beamrt::map::hamt_get` (`map.rs:263-296`) does at each level,
over the representation `FullRepr.hamt`.

At a node of level `d` with bitmap `bm` whose children are stored from `a`, a key `k` of slot
`i = hamtSlot (keyHash k) d`:
* `HamtChildren.absent`: if bit `i` of `bm` is clear, no binding of the node has a key of slot
  `i` (`hamt_get` returns `None`);
* `HamtChildren.child_at`: if bit `i` is set, the child word at `a + 8 · popBelow bm i` (the
  `(bitmap & ((1 << idx) - 1)).count_ones()` of `hamt_get`) holds exactly the node's bindings of
  slot `i`.
A child is a leaf `[K|V]` (one binding), an inner node of the next level, or a collision node
whose pairs are all its bindings (`HamtChild`). `FullRepr.hamt_root` exposes the root level, and
the bindings of the root are the map's (`FullRepr.hamt`). The key equality `key_eq` and the
hash are the runtime's; their agreement with `=` on canonical values and with `keyHash` is the
RtSym contract of the map BIFs and the open row HAMT-HASH-SSOT.
-/
import BeamcProofs.Sim.FullReprFacts

namespace BeamcProofs.Sim

open BeamcProofs.Spec

/-! ## Bit arithmetic of bitmaps -/

theorem testBit_xor_two_pow {bm i j : Nat} : (bm ^^^ 2 ^ i).testBit j = (bm.testBit j ^^ decide (i = j)) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]

theorem popBelow_zero_of_lowBit {bm i : Nat} (lb : LowBit bm i) : popBelow bm i = 0 := by
  unfold popBelow
  simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_range]
  intro j hj
  simp [lb.2 j hj]

theorem popBelow_xor {bm i j : Nat} (lb : LowBit bm j) (lt : j < i) :
    popBelow bm i = popBelow (bm ^^^ 2 ^ j) i + 1 := by
  unfold popBelow
  induction i with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.filter_append, List.length_append,
      List.length_append]
    by_cases hn : j < n
    · rw [ih hn]
      have : (bm ^^^ 2 ^ j).testBit n = bm.testBit n := by
        rw [testBit_xor_two_pow]; simp [show j ≠ n by omega]
      simp only [List.filter_cons, List.filter_nil, this]
      omega
    · obtain rfl : j = n := by omega
      have h0 : ((List.range j).filter fun k => bm.testBit k).length = 0 := by
        simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_range]
        intro k hk; simp [lb.2 k hk]
      have h1 : ((List.range j).filter fun k => (bm ^^^ 2 ^ j).testBit k).length = 0 := by
        simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_range]
        intro k hk; rw [testBit_xor_two_pow]; simp [lb.2 k hk, show j ≠ k by omega]
      have h2 : (bm ^^^ 2 ^ j).testBit j = false := by rw [testBit_xor_two_pow]; simp [lb.1]
      simp only [List.filter_cons, List.filter_nil, lb.1, h2, h0, h1]
      simp

/-! ## One level of the trie -/

/-- Every binding of a node lies in a slot whose bitmap bit is set. -/
theorem HamtChildren.slot_set {h : HeapView} :
    ∀ {d bm a c : Nat} {bs : List (FullVal × FullVal)}, HamtChildren h d bm a c bs →
      ∀ kv ∈ bs, bm.testBit (hamtSlot (h.keyHash kv.1) d) = true
  | _, _, _, _, _, .nil, _, hm => absurd hm List.not_mem_nil
  | _, _, _, _, _, .cons (d := d) (bm := bm) (i := i) lb _ _ slot rest, kv, hm => by
    rcases List.mem_append.mp hm with hm | hm
    · rw [slot kv hm]; exact lb.1
    · have := HamtChildren.slot_set rest kv hm
      rw [testBit_xor_two_pow] at this
      by_cases hs : i = hamtSlot (h.keyHash kv.1) d
      · rw [← hs]; exact lb.1
      · simpa [hs] using this

/-- **An empty slot.** A key whose slot bit is clear has no binding in the node. -/
theorem HamtChildren.absent {h : HeapView} {d bm a c : Nat} {bs : List (FullVal × FullVal)}
    (cs : HamtChildren h d bm a c bs) {k : FullVal}
    (clear : bm.testBit (hamtSlot (h.keyHash k) d) = false) : ∀ v, (k, v) ∉ bs := fun _ hm => by
  have := cs.slot_set _ hm
  simp_all

/-- **The child of a slot.** If bit `i` is set, the word at `a + 8 · popBelow bm i` is a child
holding exactly the node's bindings of slot `i`. -/
theorem HamtChildren.child_at {h : HeapView} :
    ∀ {d bm a c : Nat} {bs : List (FullVal × FullVal)}, HamtChildren h d bm a c bs →
      ∀ {i : Nat}, bm.testBit i = true →
      ∃ w bs₁, h.stable (a + 8 * popBelow bm i) = some w ∧ HamtChild h d w bs₁ ∧
        ∀ kv, kv ∈ bs₁ ↔ kv ∈ bs ∧ hamtSlot (h.keyHash kv.1) d = i
  | _, _, _, _, _, .nil, _, hi => by simp at hi
  | _, _, _, _, _, .cons (bm := bm) (a := a) (i := j) lb hw ch slot rest, i, hi => by
    by_cases e : i = j
    · subst e
      refine ⟨_, _, by rw [popBelow_zero_of_lowBit lb]; simpa using hw, ch, fun kv => ?_⟩
      constructor
      · intro hm; exact ⟨List.mem_append_left _ hm, slot kv hm⟩
      · rintro ⟨hm, hs⟩
        rcases List.mem_append.mp hm with hm | hm
        · exact hm
        · have := rest.slot_set kv hm
          rw [hs, testBit_xor_two_pow] at this
          simp [lb.1] at this
    · have lt : j < i := by
        rcases Nat.lt_or_gt_of_ne e with h | h
        · have := lb.2 i h; rw [hi] at this; contradiction
        · exact h
      have hi' : (bm ^^^ 2 ^ j).testBit i = true := by
        rw [testBit_xor_two_pow]; simp [hi, show j ≠ i by omega]
      obtain ⟨w, bs₁, hw', ch', mem⟩ := HamtChildren.child_at rest hi'
      refine ⟨w, bs₁, ?_, ch', fun kv => ?_⟩
      · rw [popBelow_xor lb lt, show a + 8 * (popBelow (bm ^^^ 2 ^ j) i + 1) =
          a + 8 + 8 * popBelow (bm ^^^ 2 ^ j) i by omega]
        exact hw'
      · rw [mem kv]
        constructor
        · rintro ⟨hm, hs⟩; exact ⟨List.mem_append_right _ hm, hs⟩
        · rintro ⟨hm, hs⟩
          rcases List.mem_append.mp hm with hm | hm
          · exact absurd (hs.symm.trans (slot kv hm)) e
          · exact ⟨hm, hs⟩

/-- **The root.** A HAMT map's root: its bitmap and children from `p + 24`, whose leaves are the
map's bindings. -/
theorem FullRepr.hamt_root {h : HeapView} {p : Nat} {es : List (FullVal × FullVal)}
    (al : p % 8 = 0) (lt : p < 2 ^ 64) {bm : Nat} (bl : bm < 2 ^ 32)
    (r : FullRepr h (BitVec.ofNat 64 (p + 2)) (.map es))
    (hmeta : h.stable (p + 8) = some (mapMeta bm 2)) :
    ∃ c leaves, HamtChildren h 0 bm (p + 24) c leaves ∧ ∀ kv, kv ∈ es ↔ kv ∈ leaves := by
  generalize hw : BitVec.ofNat 64 (p + 2) = w at r
  generalize hv : FullVal.map es = v at r
  cases r with
  | legacy r =>
    obtain ⟨old, rv, rfl⟩ := r
    cases old <;> simp [FullVal.ofVal] at hv
    generalize wordU w = u at rv
    cases rv
  | binary | subBinary | cons | tuple => cases hv
  | hamt al' lt' bl' bn cl hd hm hn cs asc mem len =>
    simp only [FullVal.map.injEq] at hv; subst hv
    obtain rfl := bv_ptr_inj al' lt' al lt (by decide) hw.symm
    obtain rfl := mapMeta_inj bl' bl (by decide) (some_eq_of hm hmeta)
    exact ⟨_, _, cs, mem⟩

end BeamcProofs.Sim
