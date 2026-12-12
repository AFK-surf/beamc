/-
**A checker for HAMT representations** (E4b witness). `HamtCheck.root` reads a HAMT map from a
word memory, with small-integer keys and values taken from a list of candidate bindings, and
returns its bindings; `HamtCheck.root_sound` proves that whatever it accepts is a `FullRepr.hamt`
of the sorted bindings, collision nodes included. A concrete witness is then one `decide` of the
checker on concrete words (`Sim/Witness/Hamt.lean`, `Sim/Witness/HamtColl.lean`).
-/
import BeamcProofs.Sim.FullReprHamt

namespace BeamcProofs.Sim

open BeamcProofs.Spec

/-! ## Membership of sorted bindings -/

theorem mem_insertKey_iff {k v : FullVal} :
    ∀ {acc : List (FullVal × FullVal)}, (∀ v', (k, v') ∉ acc) →
      ∀ p, p ∈ FullVal.insertKey k v acc ↔ p = (k, v) ∨ p ∈ acc
  | [], _, p => by simp [FullVal.insertKey]
  | (k', v') :: rest, fresh, p => by
    unfold FullVal.insertKey
    split
    · simp
    · next heq =>
      cases FullVal.keyCmp_eq_iff.mp heq
      exact absurd (List.mem_cons_self ..) (fresh v')
    · have ih := mem_insertKey_iff (k := k) (v := v) (acc := rest)
        (fun v'' h => fresh v'' (List.mem_cons_of_mem _ h)) p
      simp only [List.mem_cons, ih]
      constructor
      · rintro (h | h | h) <;> simp_all
      · rintro (h | h | h) <;> simp_all

/-- Bindings with pairwise distinct keys keep their members when sorted. -/
theorem mem_canonPairs {l : List (FullVal × FullVal)}
    (distinct : (l.map Prod.fst).Pairwise (fun a b => FullVal.keyCmp a b ≠ .eq)) (p) :
    p ∈ FullVal.canonPairs l ↔ p ∈ l := by
  unfold FullVal.canonPairs
  suffices ∀ (l acc : List (FullVal × FullVal)),
      (l.map Prod.fst).Pairwise (fun a b => FullVal.keyCmp a b ≠ .eq) →
      (∀ kv ∈ l, ∀ v', (kv.1, v') ∉ acc) →
      ∀ p, p ∈ l.foldl (fun acc (kv : FullVal × FullVal) => FullVal.insertKey kv.1 kv.2 acc) acc ↔
        p ∈ acc ∨ p ∈ l by
    simpa using this l [] distinct (by simp) p
  intro l
  induction l with
  | nil => simp
  | cons kv rest ih =>
    intro acc dist fresh p
    simp only [List.map_cons, List.pairwise_cons] at dist
    rw [List.foldl_cons, ih _ dist.2 ?_ p, mem_insertKey_iff (fresh kv (List.mem_cons_self ..)) p]
    · simp only [List.mem_cons, Prod.mk.eta]
      constructor
      · rintro ((h | h) | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inl (.inl h)
        · exact .inr h
    · intro kv' hm v' hin
      rcases (mem_insertKey_iff (fresh kv (List.mem_cons_self ..)) _).mp hin with h | h
      · have : kv'.1 = kv.1 := (Prod.mk.inj h).1
        exact dist.1 kv'.1 (List.mem_map_of_mem hm) (by rw [this, FullVal.keyCmp_self])
      · exact fresh kv' (List.mem_cons_of_mem _ hm) v' h

/-! ## The checker -/

namespace HamtCheck

/-- The binding of `candidates` whose key and value small-integer words are `kw`, `vw`. -/
def leafPair (candidates : List (Int × Int)) (kw vw : UInt64) : Option (Int × Int) :=
  candidates.find? fun (k, v) => encodeSmall k == kw && encodeSmall v == vw &&
    decide (fixMin ≤ k ∧ k ≤ fixMax) && decide (fixMin ≤ v ∧ v ≤ fixMax)

def toFull (kv : Int × Int) : FullVal × FullVal := (.int kv.1, .int kv.2)

/-- The lowest set bit of a nonzero 32-bit bitmap. -/
def lowBit (bm : Nat) : Nat := ((List.range 32).find? fun j => bm.testBit j).getD 0

def lowBitOk (bm i : Nat) : Bool := bm.testBit i && (List.range i).all fun j => !bm.testBit j

theorem lowBitOk_sound {bm i : Nat} (h : lowBitOk bm i = true) : LowBit bm i := by
  simp only [lowBitOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  exact ⟨h.1, h.2⟩

/-- The `n` key / value pairs of a collision node from `a`. -/
def pairsAt (m : Mem) (cands : List (Int × Int)) : Nat → Nat → Option (List (Int × Int))
  | 0, _ => some []
  | n + 1, a =>
    match m a, m (a + 8) with
    | some kw, some vw =>
      match leafPair cands kw vw, pairsAt m cands n (a + 16) with
      | some kv, some rest => some (kv :: rest)
      | _, _ => none
    | _, _ => none

mutual

/-- The leaves of a level-`d` child word. -/
def child (m : Mem) (hash : FullVal → UInt64) (cands : List (Int × Int)) :
    Nat → Nat → UInt64 → Option (List (Int × Int))
  | 0, _, _ => none
  | fuel + 1, d, w =>
    if w.toNat % 8 = 1 then
      let q := w.toNat - 1
      match m q, m (q + 8) with
      | some kw, some vw => (leafPair cands kw vw).map fun kv => [kv]
      | _, _ => none
    else if w.toNat % 8 = 2 ∧ d + 1 < hamtMaxDepth then
      let q := w.toNat - 2
      match m (q + 8) with
      | some mw =>
        let bm := (mw.toNat / 16 - 1) / 4
        if mw = mapMeta bm 1 ∧ bm < 2 ^ 32 ∧ bm ≠ 0 then
          match children m hash cands fuel (d + 1) bm (q + 16) with
          | some (c, bs) => if m q = some (makeHeader hdrMap (1 + c)) ∧ 1 + c < 2 ^ 58 then some bs else none
          | none => none
        else none
      | none => none
    else if w.toNat % 8 = 2 ∧ d + 1 = hamtMaxDepth then
      let q := w.toNat - 2
      match m (q + 8) with
      | some mw =>
        let n := (mw.toNat / 16 - 3) / 4
        if mw = mapMeta n 3 ∧ 2 ≤ n ∧ n < 2 ^ 57 ∧ m q = some (makeHeader hdrMap (1 + 2 * n)) then
          pairsAt m cands n (q + 16)
        else none
      | none => none
    else none

/-- The child count and leaves of the children of a level-`d` node from `a`. -/
def children (m : Mem) (hash : FullVal → UInt64) (cands : List (Int × Int)) :
    Nat → Nat → Nat → Nat → Option (Nat × List (Int × Int))
  | 0, _, _, _ => none
  | fuel + 1, d, bm, a =>
    if bm = 0 then some (0, []) else
      let i := lowBit bm
      if lowBitOk bm i then
        match m a with
        | some w =>
          match child m hash cands fuel d w, children m hash cands fuel d (bm ^^^ 2 ^ i) (a + 8) with
          | some bs₁, some (c, bs₂) =>
            if (bs₁.all fun kv => hamtSlot (hash (.int kv.1)) d == i) then some (c + 1, bs₁ ++ bs₂)
            else none
          | _, _ => none
        | none => none
      else none

end

/-- A HAMT root at `p`: its leaves, sorted into the map's bindings. -/
def root (m : Mem) (hash : FullVal → UInt64) (cands : List (Int × Int)) (fuel p : Nat) :
    Option (List (FullVal × FullVal)) :=
  match m (p + 8), m (p + 16) with
  | some mw, some nw =>
    let bm := (mw.toNat / 16 - 1) / 4
    match children m hash cands fuel 0 bm (p + 24) with
    | some (c, bs) =>
      let es := FullVal.canonPairs (bs.map toFull)
      if p % 8 = 0 ∧ p < 2 ^ 64 ∧ mw = mapMeta bm 2 ∧ bm < 2 ^ 32 ∧ bm ≠ 0 ∧ 2 + c < 2 ^ 58 ∧
          m p = some (makeHeader hdrMap (2 + c)) ∧ nw = encodeSmall es.length ∧
          ((bs.map toFull).map Prod.fst).Pairwise (fun a b => FullVal.keyCmp a b ≠ .eq) then
        some es
      else none
    | none => none
  | _, _ => none

/-! ## Soundness -/

theorem leafPair_sound {cands : List (Int × Int)} {kw vw : UInt64} {kv : Int × Int}
    (h : leafPair cands kw vw = some kv) :
    encodeSmall kv.1 = kw ∧ encodeSmall kv.2 = vw ∧ IsFixnum kv.1 ∧ IsFixnum kv.2 := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem wordU_bv (w : UInt64) : BitVec.ofNat 64 w.toNat = BitVec.ofNat 64 w.toNat := rfl

theorem small_repr {h : HeapView} {n : Int} {x : UInt64} (e : encodeSmall n = x) (hn : IsFixnum n) :
    FullRepr h (BitVec.ofNat 64 x.toNat) (.int n) := by
  subst e; exact fullRepr_small hn

theorem pairsAt_sound {h : HeapView} {cands : List (Int × Int)} :
    ∀ {n a : Nat} {bs : List (Int × Int)}, pairsAt h.stable cands n a = some bs →
      bs.length = n ∧ HamtPairs h a (bs.map toFull)
  | 0, _, bs, e => by simp only [pairsAt, Option.some.injEq] at e; subst e; exact ⟨rfl, .nil⟩
  | n + 1, a, bs, e => by
    unfold pairsAt at e
    split at e
    · next kw vw hk hv =>
      split at e
      · next kv rest hp hr =>
        simp only [Option.some.injEq] at e; subst e
        obtain ⟨ek, ev, fk, fv⟩ := leafPair_sound hp
        obtain ⟨hl, hr'⟩ := pairsAt_sound hr
        exact ⟨by simp [hl], .cons hk hv (small_repr ek fk) (small_repr ev fv) hr'⟩
      · simp at e
    · simp at e

mutual

theorem child_sound {h : HeapView} {cands : List (Int × Int)} :
    ∀ {fuel d : Nat} {w : UInt64} {bs : List (Int × Int)},
      child h.stable h.keyHash cands fuel d w = some bs → HamtChild h d w (bs.map toFull)
  | 0, _, _, _, e => by simp [child] at e
  | fuel + 1, d, w, bs, e => by
    unfold child at e
    dsimp only at e
    split at e
    · next h1 =>
      split at e
      · next kw vw hk hv =>
        simp only [Option.map_eq_some_iff] at e
        obtain ⟨kv, hp, rfl⟩ := e
        obtain ⟨ek, ev, fk, fv⟩ := leafPair_sound hp
        have hq : w = UInt64.ofNat (w.toNat - 1 + 1) := by
          rw [show w.toNat - 1 + 1 = w.toNat by omega]; simp
        rw [hq]
        exact .leaf (by omega) (by have := w.toNat_lt; omega) hk hv (small_repr ek fk)
          (small_repr ev fv)
      · simp at e
    · split at e
      · next h2 =>
        split at e
        · next mw hm =>
          split at e
          · next hb =>
            split at e
            · next c bs' hc =>
              split at e
              · next hh =>
                simp only [Option.some.injEq] at e; subst e
                have hq : w = UInt64.ofNat (w.toNat - 2 + 2) := by
                  rw [show w.toNat - 2 + 2 = w.toNat by omega]; simp
                rw [hq]
                refine .inner h2.2 (by omega) (by have := w.toNat_lt; omega) hb.2.1 hb.2.2 hh.2
                  hh.1 (hm.trans (congrArg some hb.1)) (children_sound hc)
              · simp at e
            · simp at e
          · simp at e
        · simp at e
      · split at e
        · next h3 =>
          split at e
          · next mw hm =>
            split at e
            · next hb =>
              obtain ⟨hmw, l2, ln, hd⟩ := hb
              obtain ⟨hl, hp⟩ := pairsAt_sound e
              have hq : w = UInt64.ofNat (w.toNat - 2 + 2) := by
                rw [show w.toNat - 2 + 2 = w.toNat by omega]; simp
              rw [hq]
              refine .coll h3.2 (by omega) (by have := w.toNat_lt; omega) (by simp [hl]; omega)
                (by simp [hl]; omega) (by simpa [hl] using hd)
                (by rw [hm, hmw]; simp [hl]) hp
            · simp at e
          · simp at e
        · simp at e

theorem children_sound {h : HeapView} {cands : List (Int × Int)} :
    ∀ {fuel d bm a : Nat} {c : Nat} {bs : List (Int × Int)},
      children h.stable h.keyHash cands fuel d bm a = some (c, bs) →
      HamtChildren h d bm a c (bs.map toFull)
  | 0, _, _, _, _, _, e => by simp [children] at e
  | fuel + 1, d, bm, a, c, bs, e => by
    unfold children at e
    dsimp only at e
    split at e
    · next h0 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      subst h0; exact .nil
    · split at e
      · next lb =>
        split at e
        · next w hw =>
          split at e
          · next bs₁ c' bs₂ h1 h2 =>
            split at e
            · next hs =>
              simp only [Option.some.injEq, Prod.mk.injEq] at e
              obtain ⟨rfl, rfl⟩ := e
              rw [List.map_append]
              refine .cons (lowBitOk_sound lb) hw (child_sound h1) ?_ (children_sound h2)
              intro kv hm
              simp only [List.mem_map] at hm
              obtain ⟨kv', hm', rfl⟩ := hm
              have := List.all_eq_true.mp hs kv' hm'
              simpa [toFull] using this
            · simp at e
          · simp at e
        · simp at e
      · simp at e

end

/-- **Soundness.** What the checker accepts is a HAMT representation of its sorted bindings. -/
theorem root_sound {h : HeapView} {cands : List (Int × Int)} {fuel p : Nat}
    {es : List (FullVal × FullVal)} (e : root h.stable h.keyHash cands fuel p = some es) :
    FullRepr h (BitVec.ofNat 64 (p + 2)) (.map es) := by
  unfold root at e
  split at e
  · next mw nw hm hn =>
    dsimp only at e
    split at e
    · next c bs hc =>
      split at e
      · next ok =>
        simp only [Option.some.injEq] at e; subst e
        obtain ⟨al, lt, hmw, bl, bn, cl, hd, hnw, dist⟩ := ok
        refine .hamt (leaves := bs.map toFull) al lt bl bn cl hd (hm.trans (congrArg some hmw)) (hn.trans (congrArg some hnw))
          (children_sound hc) (FullVal.canonPairs_asc _) (mem_canonPairs dist) rfl
      · simp at e
    · simp at e
  · simp at e

end HamtCheck

end BeamcProofs.Sim
