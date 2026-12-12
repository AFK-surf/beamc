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


/-! ## The whole lookup

`HamtGet h p k v` is the path `hamt_get` (`map.rs:263-296`) walks for the key `k` from the root at
`p`: at each level it takes the slot of `keyHash k`, fails if the bitmap bit is clear, otherwise
loads the child at `8 · popBelow bm slot`; a leaf `[K|V]` answers `V` when `key_eq(K, k)`, an inner
node descends one level, and a collision node scans its `n` pairs with `key_eq`. `key_eq(K, k)`
is stated as `K` representing `k`. `FullRepr.hamt_get_iff`: the walk reaches `v` exactly when
`(k, v)` is a binding of the map, so it answers `None` exactly when `k` is unbound. -/

/-- One of the `n` key / value pairs from `a` of a collision node is `(k, v)` (the `key_eq` scan
of a collision node in `hamt_get`). -/
inductive PairsGet (h : HeapView) (k v : FullVal) : Nat → Nat → Prop where
  | here {a n : Nat} {kw vw : UInt64} : h.stable a = some kw → h.stable (a + 8) = some vw →
      FullRepr h (BitVec.ofNat 64 kw.toNat) k → FullRepr h (BitVec.ofNat 64 vw.toNat) v →
      PairsGet h k v a (n + 1)
  | next {a n : Nat} : PairsGet h k v (a + 16) n → PairsGet h k v a (n + 1)

/-- The walk of `hamt_get` for `k` from the child word `w` of a level-`d` node reaches `v`. -/
inductive HamtGetAt (h : HeapView) (k v : FullVal) : Nat → UInt64 → Prop where
  | leaf {d q : Nat} {kw vw : UInt64} : q % 8 = 0 → q < 2 ^ 64 →
      h.stable q = some kw → h.stable (q + 8) = some vw →
      FullRepr h (BitVec.ofNat 64 kw.toNat) k → FullRepr h (BitVec.ofNat 64 vw.toNat) v →
      HamtGetAt h k v d (UInt64.ofNat (q + 1))
  | inner {d q bm : Nat} {w : UInt64} : q % 8 = 0 → q < 2 ^ 64 → bm < 2 ^ 32 →
      h.stable (q + 8) = some (mapMeta bm 1) →
      bm.testBit (hamtSlot (h.keyHash k) (d + 1)) = true →
      h.stable (q + 16 + 8 * popBelow bm (hamtSlot (h.keyHash k) (d + 1))) = some w →
      HamtGetAt h k v (d + 1) w → HamtGetAt h k v d (UInt64.ofNat (q + 2))
  | coll {d q n : Nat} : q % 8 = 0 → q < 2 ^ 64 → n < 2 ^ 57 →
      h.stable (q + 8) = some (mapMeta n 3) → PairsGet h k v (q + 16) n →
      HamtGetAt h k v d (UInt64.ofNat (q + 2))

/-- The walk of `hamt_get` for `k` from the HAMT root at `p` reaches `v`. -/
def HamtGet (h : HeapView) (p : Nat) (k v : FullVal) : Prop :=
  ∃ bm w, bm < 2 ^ 32 ∧ h.stable (p + 8) = some (mapMeta bm 2) ∧
    bm.testBit (hamtSlot (h.keyHash k) 0) = true ∧
    h.stable (p + 24 + 8 * popBelow bm (hamtSlot (h.keyHash k) 0)) = some w ∧
    HamtGetAt h k v 0 w

theorem mapMeta_inj57 {x y k j : Nat} (hx : x < 2 ^ 57) (hy : y < 2 ^ 57) (hk : k < 4)
    (hj : j < 4) (e : mapMeta x k = mapMeta y j) : x = y ∧ k = j := by
  unfold mapMeta at e
  have := encodeSmall_inj (by unfold IsFixnum fixMin fixMax; omega)
    (by unfold IsFixnum fixMin fixMax; omega) e
  omega

theorem PairsGet.sound {h : HeapView} {k v : FullVal} {a n : Nat} (g : PairsGet h k v a n) :
    ∀ {bs : List (FullVal × FullVal)}, HamtPairs h a bs → n = bs.length → (k, v) ∈ bs := by
  induction g with
  | here hk hv rk rv =>
    intro bs ps hn
    cases ps with
    | nil => simp at hn
    | cons hk' hv' rk' rv' _ =>
      obtain rfl := some_eq_of hk hk'
      obtain rfl := some_eq_of hv hv'
      rw [FullRepr.functional' rk rk' rfl, FullRepr.functional' rv rv' rfl]
      simp
  | next _ ih =>
    intro bs ps hn
    cases ps with
    | nil => simp at hn
    | cons _ _ _ _ rest => exact List.mem_cons_of_mem _ (ih rest (by simpa using hn))

theorem PairsGet.complete {h : HeapView} {k v : FullVal} {bs : List (FullVal × FullVal)} :
    ∀ {a : Nat}, HamtPairs h a bs → (k, v) ∈ bs → PairsGet h k v a bs.length := by
  induction bs with
  | nil => intro _ _ hm; simp at hm
  | cons kv bs ih =>
    intro a ps hm
    cases ps with
    | cons hk hv rk rv rest =>
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact .here hk hv rk rv
      · exact .next (ih rest hm)

/-- **Soundness of a step.** A walk from a child reaches only bindings the child holds. -/
theorem HamtGetAt.sound {h : HeapView} {k v : FullVal} {d : Nat} {w : UInt64}
    (g : HamtGetAt h k v d w) :
    ∀ {d' : Nat} {w' : UInt64} {bs : List (FullVal × FullVal)}, HamtChild h d' w' bs → d = d' →
      w = w' → (k, v) ∈ bs := by
  induction g with
  | leaf al lt hk hv rk rv =>
    intro d' w' bs ch _ ew
    cases ch with
    | leaf al' lt' hk' hv' rk' rv' =>
      obtain rfl := ptr_inj al lt al' lt' (by decide) ew
      obtain rfl := some_eq_of hk hk'
      obtain rfl := some_eq_of hv hv'
      rw [FullRepr.functional' rk rk' rfl, FullRepr.functional' rv rv' rfl]
      simp
    | inner _ al' lt' => exact absurd ew (uptr_ne al lt al' lt')
    | coll _ al' lt' => exact absurd ew (uptr_ne al lt al' lt')
  | inner al lt bl hm bit hw _ ih =>
    intro d' w' bs ch ed ew
    cases ch with
    | leaf al' lt' => exact absurd ew.symm (uptr_ne al' lt' al lt)
    | inner _ al' lt' bl' _ _ _ hm' cs =>
      obtain rfl := ptr_inj al lt al' lt' (by decide) ew
      subst ed
      obtain rfl := mapMeta_inj bl bl' (by decide) (some_eq_of hm hm')
      obtain ⟨w0, bs₁, hw0, ch0, mem⟩ := cs.child_at bit
      obtain rfl := some_eq_of hw hw0
      exact ((mem _).1 (ih ch0 rfl rfl)).1
    | coll _ al' lt' _ lb' _ hm' _ =>
      obtain rfl := ptr_inj al lt al' lt' (by decide) ew
      have := (mapMeta_inj57 (by omega) lb' (by decide) (by decide) (some_eq_of hm hm')).2
      omega
  | coll al lt nl hm pg =>
    intro d' w' bs ch _ ew
    cases ch with
    | leaf al' lt' => exact absurd ew.symm (uptr_ne al' lt' al lt)
    | inner _ al' lt' bl' _ _ _ hm' _ =>
      obtain rfl := ptr_inj al lt al' lt' (by decide) ew
      have := (mapMeta_inj57 nl (by omega) (by decide) (by decide) (some_eq_of hm hm')).2
      omega
    | coll _ al' lt' _ lb' _ hm' ps =>
      obtain rfl := ptr_inj al lt al' lt' (by decide) ew
      have := (mapMeta_inj57 nl lb' (by decide) (by decide) (some_eq_of hm hm')).1
      exact pg.sound ps this

/-- **Completeness of a step.** Every binding a child holds is reached by the walk for its key. -/
theorem HamtGetAt.complete {h : HeapView} {k v : FullVal} {d : Nat} {w : UInt64}
    {bs : List (FullVal × FullVal)} (ch : HamtChild h d w bs) (hm : (k, v) ∈ bs) :
    HamtGetAt h k v d w := by
  cases ch with
  | leaf al lt hk hv rk rv =>
    simp only [List.mem_singleton] at hm
    cases hm
    exact .leaf al lt hk hv rk rv
  | inner dl al lt bl _ _ _ hm' cs =>
    have bit := cs.slot_set _ hm
    obtain ⟨w', bs₁, hw', ch', mem⟩ := cs.child_at bit
    exact .inner al lt bl hm' bit hw' (HamtGetAt.complete ch' ((mem _).2 ⟨hm, rfl⟩))
  | coll _ al lt _ lb _ hm' ps =>
    exact .coll al lt lb hm' (PairsGet.complete ps hm)
termination_by hamtMaxDepth - d
decreasing_by omega

theorem FullRepr.hamt_meta {h : HeapView} {p : Nat} {es : List (FullVal × FullVal)}
    (al : p % 8 = 0) (lt : p < 2 ^ 64) (r : FullRepr h (BitVec.ofNat 64 (p + 2)) (.map es)) :
    ∃ bm, bm < 2 ^ 32 ∧ h.stable (p + 8) = some (mapMeta bm 2) := by
  generalize hw : BitVec.ofNat 64 (p + 2) = w at r
  generalize hv : FullVal.map es = v at r
  cases r with
  | legacy r =>
    obtain ⟨old, rv, rfl⟩ := r
    cases old <;> simp [FullVal.ofVal] at hv
    generalize wordU w = u at rv
    cases rv
  | binary | subBinary | cons | tuple => cases hv
  | hamt al' lt' bl' _ _ _ hm =>
    obtain rfl := bv_ptr_inj al' lt' al lt (by decide) hw.symm
    exact ⟨_, bl', hm⟩

/-- **The lookup.** On a HAMT map, the walk of `hamt_get` for `k` reaches `v` exactly when
`(k, v)` is a binding of the map; in particular it fails exactly when `k` is unbound. -/
theorem FullRepr.hamt_get_iff {h : HeapView} {p : Nat} {es : List (FullVal × FullVal)}
    (al : p % 8 = 0) (lt : p < 2 ^ 64) (r : FullRepr h (BitVec.ofNat 64 (p + 2)) (.map es))
    {k v : FullVal} : HamtGet h p k v ↔ (k, v) ∈ es := by
  obtain ⟨bm, bl, hmeta⟩ := FullRepr.hamt_meta al lt r
  obtain ⟨c, leaves, cs, mem⟩ := FullRepr.hamt_root al lt bl r hmeta
  rw [mem]
  constructor
  · rintro ⟨bm', w, bl', hm', bit, hw, g⟩
    obtain rfl := mapMeta_inj bl' bl (by decide) (some_eq_of hm' hmeta)
    obtain ⟨w0, bs₁, hw0, ch, mem₁⟩ := cs.child_at bit
    obtain rfl := some_eq_of hw hw0
    exact ((mem₁ _).1 (g.sound ch rfl rfl)).1
  · intro hm
    have bit := cs.slot_set _ hm
    obtain ⟨w0, bs₁, hw0, ch, mem₁⟩ := cs.child_at bit
    exact ⟨bm, w0, bl, hmeta, bit, hw0, HamtGetAt.complete ch ((mem₁ _).2 ⟨hm, rfl⟩)⟩

end BeamcProofs.Sim
