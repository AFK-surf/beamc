/-
Facts about `FullRepr` (G2) and the `MachEv` heap view that the F0 template lemmas use.

* `FullRepr.functional`: in a fixed view a word represents at most one value (from
  `RefinesVal.functional`, `Spec/Value.lean`).
* `FullRepr.not_nonValue`: no value is represented by `THE_NON_VALUE` (`0x13`), so "returned
  `0x13`" and "returned a value" never both hold.
* `MachEv.heapView_write_outside`: a 64-bit store that stays outside the young generation
  `[youngLo, heap reg)` leaves the heap view unchanged (spills go to the stack).
* `MachEv.heapView_congr`: the view only reads memory, the process part and the heap register.
-/
import BeamcProofs.Sim.MachEv
import BeamcProofs.Sim.MachToIsa.X86Frame

namespace BeamcProofs.Sim

open BeamcProofs.Spec

/-! ## Functionality -/

theorem bv_ptr_toNat {p k : Nat} (al : p % 8 = 0) (lt : p < 2 ^ 64) (hk : k < 8) :
    (BitVec.ofNat 64 (p + k)).toNat = p + k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem bv_ptr_inj {p q k : Nat} (al : p % 8 = 0) (lt : p < 2 ^ 64) (ql : q % 8 = 0)
    (qt : q < 2 ^ 64) (hk : k < 8) (e : BitVec.ofNat 64 (p + k) = BitVec.ofNat 64 (q + k)) :
    p = q := by
  have := congrArg BitVec.toNat e
  rw [bv_ptr_toNat al lt hk, bv_ptr_toNat ql qt hk] at this
  omega

theorem wordU_ptr {p k : Nat} (al : p % 8 = 0) (lt : p < 2 ^ 64) (hk : k < 8) :
    wordU (BitVec.ofNat 64 (p + k)) = UInt64.ofNat (p + k) := by
  unfold wordU; rw [bv_ptr_toNat al lt hk]

theorem uint64_ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (e : UInt64.ofNat a = UInt64.ofNat b) : a = b := by
  have := congrArg UInt64.toNat e
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact this

theorem some_eq_of {a b : UInt64} {x : Option UInt64} (ha : x = some a) (hb : x = some b) :
    a = b := by
  rw [ha] at hb; exact Option.some.inj hb

/-- A legacy boxed word points at a tuple, float or bignum header. -/
theorem _root_.BeamcProofs.Spec.RefinesVal.boxed_hdr {m : Mem} {w : UInt64} {v : Val} (r : RefinesVal m w v) {p : Nat}
    (al : p % 8 = 0) (lt : p < 2 ^ 64) (e : w = UInt64.ofNat (p + 2)) :
    ∃ st ar, (st = hdrTuple ∨ st = hdrFloat ∨ st = hdrBignumPos ∨ st = hdrBignumNeg) ∧
      ar < 2 ^ 58 ∧ m p = some (makeHeader st ar) := by
  have c := congrArg wordClass e
  rw [wordClass_boxed al lt] at c
  cases r with
  | small => rw [wordClass_small] at c; omega
  | atom ha => rw [wordClass_atom ha] at c; omega
  | nil => rw [wordClass_nil] at c; omega
  | pid hn => rw [wordClass_pid hn] at c; omega
  | cons al' lt' => rw [wordClass_list al' lt'] at c; omega
  | tuple al' lt' ln hd =>
    obtain rfl := ptr_inj al' lt' al lt (by decide) e
    exact ⟨_, _, .inl rfl, ln, hd⟩
  | float al' lt' hd =>
    obtain rfl := ptr_inj al' lt' al lt (by decide) e
    exact ⟨_, _, .inr (.inl rfl), by decide, hd⟩
  | bignum al' lt' _ ln hd =>
    obtain rfl := ptr_inj al' lt' al lt (by decide) e
    refine ⟨_, _, ?_, ln, hd⟩
    split <;> simp

/-- A root binary has a heap-binary or ProcBin header. -/
theorem BinRoot.hdr {h : HeapView} {p : Nat} {s : BitSlice} (b : BinRoot h p s) :
    ∃ st ar, (st = hdrHeapBin ∨ st = hdrRefcBin) ∧ ar < 2 ^ 58 ∧
      h.stable p = some (makeHeader st ar) := by
  cases b with
  | heap ln _ hd => exact ⟨_, _, .inl rfl, by omega, hd⟩
  | refc _ _ hd => exact ⟨_, _, .inr rfl, by decide, hd⟩

theorem WordsAt.functional {m : Mem} :
    ∀ {a : Nat} {ws ws' : List UInt64}, ws.length = ws'.length → WordsAt m a ws →
      WordsAt m a ws' → ws = ws'
  | _, [], [], _, _, _ => rfl
  | _, _ :: _, _ :: _, hl, ⟨h1, t1⟩, ⟨h2, t2⟩ => by
    rw [some_eq_of h1 h2, WordsAt.functional (by simpa using hl) t1 t2]

/-- A root binary object holds one bitstring. -/
theorem BinRoot.functional {h : HeapView} {p : Nat} {s s' : BitSlice} (b : BinRoot h p s)
    (b' : BinRoot h p s') : s = s' := by
  cases b with
  | heap ln bl hd hb ws =>
    cases b' with
    | heap ln' bl' hd' hb' ws' =>
      have hh := makeHeader_injective (by decide) (by decide) (by omega) (by omega)
        (some_eq_of hd hd')
      have hl := Nat.add_right_cancel hh.2
      obtain rfl := WordsAt.functional hl ws ws'
      obtain rfl := uint64_ofNat_inj (by omega) (by omega) (some_eq_of hb hb')
      rfl
    | refc _ _ hd2 =>
      have := (makeHeader_injective (by decide) (by decide) (by omega) (by decide)
        (some_eq_of hd hd2)).1
      simp [hdrHeapBin, hdrRefcBin] at this
  | refc ln rl hd hl hr hp hle =>
    cases b' with
    | heap ln' _ hd2 =>
      have := (makeHeader_injective (by decide) (by decide) (by decide) (by omega)
        (some_eq_of hd hd2)).1
      simp [hdrHeapBin, hdrRefcBin] at this
    | refc ln' rl' hd' hl' hr' hp' hle' =>
      obtain rfl := uint64_ofNat_inj (by omega) (by omega) (some_eq_of hl hl')
      obtain rfl := uint64_ofNat_inj rl rl' (some_eq_of hr hr')
      rw [hp] at hp'
      cases hp'
      rfl

theorem hdr_legacy_ne_bin {st ar st' ar' : Nat}
    (hs : st = hdrTuple ∨ st = hdrFloat ∨ st = hdrBignumPos ∨ st = hdrBignumNeg)
    (hs' : st' = hdrHeapBin ∨ st' = hdrRefcBin ∨ st' = hdrSubBin) (ha : ar < 2 ^ 58)
    (ha' : ar' < 2 ^ 58) : makeHeader st ar ≠ makeHeader st' ar' := by
  intro e
  have := (makeHeader_injective (by rcases hs with rfl | rfl | rfl | rfl <;> decide)
    (by rcases hs' with rfl | rfl | rfl <;> decide) ha ha' e).1
  rcases hs with rfl | rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl <;>
    simp [hdrTuple, hdrFloat, hdrBignumPos, hdrBignumNeg, hdrHeapBin, hdrRefcBin, hdrSubBin] at this

theorem hdr_root_ne_sub {st ar : Nat} (hs : st = hdrHeapBin ∨ st = hdrRefcBin)
    (ha : ar < 2 ^ 58) : makeHeader st ar ≠ makeHeader hdrSubBin 3 := by
  intro e
  have := (makeHeader_injective (by rcases hs with rfl | rfl <;> decide) (by decide) ha
    (by decide) e).1
  rcases hs with rfl | rfl <;> simp [hdrHeapBin, hdrRefcBin, hdrSubBin] at this

/-- Two headers read at one address agree in subtag and arity. -/
theorem hdr_same {m : Mem} {p st ar st' ar' : Nat} (h₁ : m p = some (makeHeader st ar))
    (h₂ : m p = some (makeHeader st' ar')) (hs : st < 64) (hs' : st' < 64) (ha : ar < 2 ^ 58)
    (ha' : ar' < 2 ^ 58) : st = st' ∧ ar = ar' :=
  makeHeader_injective hs hs' ha ha' (some_eq_of h₁ h₂)

/-- The subtag classes of the boxed objects (legacy, binaries, tuples, maps). -/
def BoxedSt (st : Nat) : Prop :=
  st = hdrTuple ∨ st = hdrFloat ∨ st = hdrBignumPos ∨ st = hdrBignumNeg ∨ st = hdrHeapBin ∨
    st = hdrRefcBin ∨ st = hdrSubBin ∨ st = hdrMap

theorem wordU_ofNat_toNat (x : UInt64) : wordU (BitVec.ofNat 64 x.toNat) = x := by
  unfold wordU; simp

theorem bv_ptr_class {p k q j : Nat} (al : p % 8 = 0) (lt : p < 2 ^ 64) (ql : q % 8 = 0)
    (qt : q < 2 ^ 64) (hk : k < 8) (hj : j < 8) (hne : k ≠ j) :
    BitVec.ofNat 64 (p + k) ≠ BitVec.ofNat 64 (q + j) := by
  intro e
  have := congrArg BitVec.toNat e
  rw [bv_ptr_toNat al lt hk, bv_ptr_toNat ql qt hj] at this
  omega

/-- The word of a legacy derivation never is a pointer of another tag, and a boxed legacy word
reads a legacy header. Every legacy word's class is one of the immediate classes, the list class
or the boxed class with a tuple, float or bignum header. -/
theorem legacy_ptr_inv {m : Mem} {w : UInt64} {old : Val} (r : RefinesVal m w old) {q k : Nat}
    (ql : q % 8 = 0) (qt : q < 2 ^ 64) (hk : k = 1 ∨ k = 2) (e : w = UInt64.ofNat (q + k)) :
    (k = 1 ∧ ∃ a b hw tw, old = .cons a b ∧ m q = some hw ∧ m (q + 8) = some tw) ∨
    (k = 2 ∧ ∃ st ar, (st = hdrTuple ∨ st = hdrFloat ∨ st = hdrBignumPos ∨ st = hdrBignumNeg) ∧
      ar < 2 ^ 58 ∧ m q = some (makeHeader st ar)) := by
  have c := congrArg wordClass e
  rcases hk with rfl | rfl
  · rw [wordClass_list ql qt] at c
    cases r with
    | small => rw [wordClass_small] at c; omega
    | atom ha => rw [wordClass_atom ha] at c; omega
    | nil => rw [wordClass_nil] at c; omega
    | pid hn => rw [wordClass_pid hn] at c; omega
    | cons al lt hh ht =>
      obtain rfl := ptr_inj al lt ql qt (by decide) e
      exact .inl ⟨rfl, _, _, _, _, rfl, hh, ht⟩
    | tuple al lt => rw [wordClass_boxed al lt] at c; omega
    | float al lt => rw [wordClass_boxed al lt] at c; omega
    | bignum al lt => rw [wordClass_boxed al lt] at c; omega
  · exact .inr ⟨rfl, r.boxed_hdr ql qt e⟩

theorem legacy_hdr_ne {st ar st' ar' : Nat}
    (hs : st = hdrTuple ∨ st = hdrFloat ∨ st = hdrBignumPos ∨ st = hdrBignumNeg)
    (hs' : st' = hdrHeapBin ∨ st' = hdrRefcBin ∨ st' = hdrSubBin ∨ st' = hdrMap)
    (ha : ar < 2 ^ 58) (ha' : ar' < 2 ^ 58) : makeHeader st ar ≠ makeHeader st' ar' := by
  intro e
  have := (makeHeader_injective (by rcases hs with rfl | rfl | rfl | rfl <;> decide)
    (by rcases hs' with rfl | rfl | rfl | rfl <;> decide) ha ha' e).1
  rcases hs with rfl | rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl | rfl <;>
    simp [hdrTuple, hdrFloat, hdrBignumPos, hdrBignumNeg, hdrHeapBin, hdrRefcBin, hdrSubBin,
      hdrMap] at this

/-! ### A legacy representation against any other -/

mutual

/-- A word with a legacy refinement represents only the lifted legacy value. -/
theorem legacy_vs {h : HeapView} :
    ∀ {w : UInt64} {old : Val}, RefinesVal h.stable w old →
      ∀ {w' : BitVec 64} {v' : FullVal}, FullRepr h w' v' → wordU w' = w → v' = FullVal.ofVal old
  | _, _, r, _, _, .legacy ⟨o', r', eq'⟩, e => by
    subst eq'; rw [RefinesVal.functional r' r e]
  | _, _, r, _, _, .binary al lt b, e => by
    rw [wordU_ptr al lt (by decide)] at e
    rcases legacy_ptr_inv r al lt (.inr rfl) e.symm with ⟨h1, _⟩ | ⟨_, st, ar, hs, ha, hd⟩
    · omega
    obtain ⟨st', ar', hs', ha', hd'⟩ := b.hdr
    exact absurd (some_eq_of hd hd') (legacy_hdr_ne hs (hs'.elim .inl (.inr ∘ .inl)) ha ha')
  | _, _, r, _, _, .subBinary al lt _ _ _ _ hd' .., e => by
    rw [wordU_ptr al lt (by decide)] at e
    rcases legacy_ptr_inv r al lt (.inr rfl) e.symm with ⟨h1, _⟩ | ⟨_, st, ar, hs, ha, hd⟩
    · omega
    exact absurd (some_eq_of hd hd') (legacy_hdr_ne hs (.inr (.inr (.inl rfl))) ha (by decide))
  | _, _, r, _, _, .hamt al lt _ _ cl hd' .., e => by
    rw [wordU_ptr al lt (by decide)] at e
    rcases legacy_ptr_inv r al lt (.inr rfl) e.symm with ⟨h1, _⟩ | ⟨_, st, ar, hs, ha, hd⟩
    · omega
    exact absurd (some_eq_of hd hd') (legacy_hdr_ne hs (.inr (.inr (.inr rfl))) ha cl)
  | _, _, r, _, _, .flat al lt nl _ _ hd' .., e => by
    rw [wordU_ptr al lt (by decide)] at e
    rcases legacy_ptr_inv r al lt (.inr rfl) e.symm with ⟨h1, _⟩ | ⟨_, st, ar, hs, ha, hd⟩
    · omega
    exact absurd (some_eq_of hd hd') (legacy_hdr_ne hs (.inr (.inr (.inr rfl))) ha (by omega))
  | _, _, r, _, _, .cons al' lt' hh' ht' rh' rt', e =>
    match r, e with
    | .cons al lt hh ht rh rt, e => by
      rw [wordU_ptr al' lt' (by decide)] at e
      obtain rfl := ptr_inj al' lt' al lt (by decide) e
      obtain rfl := some_eq_of hh hh'
      obtain rfl := some_eq_of ht ht'
      simp only [FullVal.ofVal]
      rw [legacy_vs rh rh' (wordU_ofNat_toNat _), legacy_vs rt rt' (wordU_ofNat_toNat _)]
    | .small _, e | .atom _, e | .nil, e | .pid _, e | .tuple .., e | .float .., e
    | .bignum .., e => by
      exfalso
      rw [wordU_ptr al' lt' (by decide)] at e
      have c := congrArg wordClass e
      rw [wordClass_list al' lt'] at c
      first
      | (rw [wordClass_small] at c; omega)
      | (rw [wordClass_atom ‹_›] at c; omega)
      | (rw [wordClass_nil] at c; omega)
      | (rw [wordClass_pid ‹_›] at c; omega)
      | (rw [wordClass_boxed ‹_› ‹_›] at c; omega)
  | _, _, r, _, _, .tuple al' lt' ln' hd' es', e =>
    match r, e with
    | .tuple al lt ln hd es, e => by
      rw [wordU_ptr al' lt' (by decide)] at e
      obtain rfl := ptr_inj al' lt' al lt (by decide) e
      obtain ⟨-, hlen⟩ := hdr_same hd hd' (by decide) (by decide) ln ln'
      simp only [FullVal.ofVal]
      rw [legacyElems_vs es es' (by rw [hlen])]
    | .float al lt hd _, e => by
      exfalso
      rw [wordU_ptr al' lt' (by decide)] at e
      obtain rfl := ptr_inj al' lt' al lt (by decide) e
      have := (hdr_same hd hd' (by decide) (by decide) (by decide) ln').1
      simp [hdrFloat, hdrTuple] at this
    | .bignum al lt _ ln hd _ _, e => by
      exfalso
      rw [wordU_ptr al' lt' (by decide)] at e
      obtain rfl := ptr_inj al' lt' al lt (by decide) e
      have := (hdr_same hd hd' (by split <;> decide) (by decide) ln ln').1
      split at this <;> simp [hdrBignumNeg, hdrBignumPos, hdrTuple] at this
    | .small _, e | .atom _, e | .nil, e | .pid _, e | .cons .., e => by
      exfalso
      rw [wordU_ptr al' lt' (by decide)] at e
      have c := congrArg wordClass e
      rw [wordClass_boxed al' lt'] at c
      first
      | (rw [wordClass_small] at c; omega)
      | (rw [wordClass_atom ‹_›] at c; omega)
      | (rw [wordClass_nil] at c; omega)
      | (rw [wordClass_pid ‹_›] at c; omega)
      | (rw [wordClass_list ‹_› ‹_›] at c; omega)

theorem legacyElems_vs {h : HeapView} :
    ∀ {a : Nat} {olds : List Val} {es : List FullVal}, RefinesElems h.stable a olds →
      ElemsRepr h a es → es.length = olds.length → es = FullVal.ofVals olds
  | _, _, _, .nil, .nil, _ => rfl
  | _, _, _, .nil, .cons .., l => by simp at l
  | _, _, _, .cons .., .nil, l => by simp at l
  | _, _, _, .cons hw re rs, .cons hw' re' rs', l => by
    obtain rfl := some_eq_of hw hw'
    simp only [FullVal.ofVals]
    rw [legacy_vs re re' (wordU_ofNat_toNat _), legacyElems_vs rs rs' (by simpa using l)]

end

/-! ### Small facts for the new constructors -/

theorem mapMeta_inj {x y k : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hk : k < 4)
    (e : mapMeta x k = mapMeta y k) : x = y := by
  unfold mapMeta at e
  have := encodeSmall_inj (by unfold IsFixnum fixMin fixMax; omega)
    (by unfold IsFixnum fixMin fixMax; omega) e
  omega

theorem mapMeta_kind {x y k j : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hk : k < 4) (hj : j < 4)
    (e : mapMeta x k = mapMeta y j) : k = j := by
  unfold mapMeta at e
  have := encodeSmall_inj (by unfold IsFixnum fixMin fixMax; omega)
    (by unfold IsFixnum fixMin fixMax; omega) e
  omega

theorem lowBit_unique {bm i j : Nat} (hi : LowBit bm i) (hj : LowBit bm j) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := hj.2 i h; rw [hi.1] at this; contradiction
  · exact h
  · have := hi.2 j h; rw [hj.1] at this; contradiction

theorem lowBit_ne_zero {i : Nat} : ¬ LowBit 0 i := by
  intro h; simp [LowBit] at h

theorem uptr_ne {p q : Nat} (al : p % 8 = 0) (lt : p < 2 ^ 64) (ql : q % 8 = 0) (qt : q < 2 ^ 64) :
    UInt64.ofNat (p + 1) ≠ UInt64.ofNat (q + 2) := by
  intro e
  have := congrArg UInt64.toNat e
  rw [ptr_toNat al lt (by decide), ptr_toNat ql qt (by decide)] at this
  omega

theorem bv_ofNat_toNat_ptr {p k : Nat} (al : p % 8 = 0) (lt : p < 2 ^ 64) (hk : k < 8) :
    BitVec.ofNat 64 (UInt64.ofNat (p + k)).toNat = BitVec.ofNat 64 (p + k) := by
  rw [ptr_toNat al lt hk]

/-- Two lists ascending in the key order with the same members are equal. -/
theorem keysAsc_eq_of_mem {l₁ l₂ : List (FullVal × FullVal)} (s₁ : FullVal.KeysAsc l₁)
    (s₂ : FullVal.KeysAsc l₂) (mem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ :=
  (FullVal.sublist_of_subset_sorted FullVal.keyLt_irrefl FullVal.keyLt_trans s₁ s₂
    (fun x hx => (mem x).mp hx)).antisymm
    (FullVal.sublist_of_subset_sorted FullVal.keyLt_irrefl FullVal.keyLt_trans s₂ s₁
      (fun x hx => (mem x).mpr hx))

/-! ### Functionality -/

/-- Two different boxed subtags cannot be read at one address. -/
theorem hdr_clash {m : Mem} {p st ar st' ar' : Nat} (h₁ : m p = some (makeHeader st ar))
    (h₂ : m p = some (makeHeader st' ar')) (hs : st < 64) (hs' : st' < 64) (ha : ar < 2 ^ 58)
    (ha' : ar' < 2 ^ 58) (ne : st ≠ st') : False :=
  ne (hdr_same h₁ h₂ hs hs' ha ha').1

mutual

theorem FullRepr.functional' {h : HeapView} :
    ∀ {w w' : BitVec 64} {v v' : FullVal}, FullRepr h w v → FullRepr h w' v' → w = w' → v = v'
  | _, _, _, _, .legacy ⟨o, r, rfl⟩, r', e => (legacy_vs r r' (by rw [e])).symm
  | _, _, _, _, .binary al lt b, r', e =>
    match r', e with
    | .legacy ⟨o, r, rfl⟩, e => legacy_vs r (.binary al lt b) (by rw [e])
    | .binary al' lt' b', e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      rw [b.functional b']
    | .subBinary al' lt' _ _ _ _ hd' .., e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      obtain ⟨st, ar, hs, ha, hd⟩ := b.hdr
      exact absurd (some_eq_of hd hd') (hdr_root_ne_sub hs ha)
    | .cons al' lt' .., e => absurd e (bv_ptr_class al lt al' lt' (by decide) (by decide) (by decide))
    | .tuple al' lt' ln' hd' _, e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      obtain ⟨st, ar, hs, ha, hd⟩ := b.hdr
      rcases hs with rfl | rfl <;> exact (hdr_clash hd hd' (by decide) (by decide) (by omega) (by omega) (by decide)).elim
    | .hamt al' lt' _ _ cl' hd' .., e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      obtain ⟨st, ar, hs, ha, hd⟩ := b.hdr
      rcases hs with rfl | rfl <;> exact (hdr_clash hd hd' (by decide) (by decide) (by omega) (by omega) (by decide)).elim
    | .flat al' lt' nl' _ _ hd' .., e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      obtain ⟨st, ar, hs, ha, hd⟩ := b.hdr
      rcases hs with rfl | rfl <;> exact (hdr_clash hd hd' (by decide) (by decide) (by omega) (by omega) (by decide)).elim
  | _, _, _, _, .subBinary al lt ql qt sz of hd hs ho hq b ex, r', e =>
    match r', e with
    | .legacy ⟨o, r, rfl⟩, e =>
      legacy_vs r (.subBinary al lt ql qt sz of hd hs ho hq b ex) (by rw [e])
    | .binary al' lt' b', e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      obtain ⟨st, ar, hs', ha, hd'⟩ := b'.hdr
      exact absurd (some_eq_of hd' hd) (hdr_root_ne_sub hs' ha)
    | .subBinary al' lt' ql' qt' sz' of' _ hs' ho' hq' b' ex', e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      obtain rfl := uint64_ofNat_inj sz sz' (some_eq_of hs hs')
      obtain rfl := uint64_ofNat_inj (by omega) (by omega) (some_eq_of ho ho')
      have hqq := Nat.add_right_cancel
        (uint64_ofNat_inj (by omega) (by omega) (some_eq_of hq hq'))
      subst hqq
      have hr := b.functional b'
      subst hr
      rw [ex] at ex'
      cases ex'
      rfl
    | .cons al' lt' .., e => absurd e (bv_ptr_class al lt al' lt' (by decide) (by decide) (by decide))
    | .tuple al' lt' ln' hd' _, e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      exact (hdr_clash hd hd' (by decide) (by decide) (by omega) (by omega) (by decide)).elim
    | .hamt al' lt' _ _ cl' hd' .., e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      exact (hdr_clash hd hd' (by decide) (by decide) (by omega) (by omega) (by decide)).elim
    | .flat al' lt' nl' _ _ hd' .., e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      exact (hdr_clash hd hd' (by decide) (by decide) (by omega) (by omega) (by decide)).elim
  | _, _, _, _, .cons al lt hh ht rh rt, r', e =>
    match r', e with
    | .legacy ⟨o, r, rfl⟩, e => legacy_vs r (.cons al lt hh ht rh rt) (by rw [e])
    | .cons al' lt' hh' ht' rh' rt', e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      obtain rfl := some_eq_of hh hh'
      obtain rfl := some_eq_of ht ht'
      rw [FullRepr.functional' rh rh' rfl, FullRepr.functional' rt rt' rfl]
    | .binary al' lt' _, e | .subBinary al' lt' .., e | .tuple al' lt' .., e | .hamt al' lt' .., e
    | .flat al' lt' .., e =>
      absurd e (bv_ptr_class al lt al' lt' (by decide) (by decide) (by decide))
  | _, _, _, _, .tuple al lt ln hd es, r', e =>
    match r', e with
    | .legacy ⟨o, r, rfl⟩, e => legacy_vs r (.tuple al lt ln hd es) (by rw [e])
    | .tuple al' lt' ln' hd' es', e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      obtain ⟨-, hlen⟩ := hdr_same hd hd' (by decide) (by decide) ln ln'
      rw [ElemsRepr.functional es es' hlen]
    | .binary al' lt' b', e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      obtain ⟨st, ar, hs, ha, hd'⟩ := b'.hdr
      rcases hs with rfl | rfl <;> exact (hdr_clash hd hd' (by decide) (by decide) (by omega) (by omega) (by decide)).elim
    | .subBinary al' lt' _ _ _ _ hd' .., e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      exact (hdr_clash hd hd' (by decide) (by decide) (by omega) (by omega) (by decide)).elim
    | .hamt al' lt' _ _ cl' hd' .., e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      exact (hdr_clash hd hd' (by decide) (by decide) (by omega) (by omega) (by decide)).elim
    | .flat al' lt' nl' _ _ hd' .., e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      exact (hdr_clash hd hd' (by decide) (by decide) (by omega) (by omega) (by decide)).elim
    | .cons al' lt' .., e => absurd e (bv_ptr_class al lt al' lt' (by decide) (by decide) (by decide))
  | _, _, _, _, .hamt al lt bl bn cl hd hm hn cs asc mem len, r', e =>
    match r', e with
    | .legacy ⟨o, r, rfl⟩, e => legacy_vs r (.hamt al lt bl bn cl hd hm hn cs asc mem len) (by rw [e])
    | .hamt al' lt' bl' bn' cl' hd' hm' hn' cs' asc' mem' len', e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      obtain rfl := mapMeta_inj bl bl' (by decide) (some_eq_of hm hm')
      obtain rfl := HamtChildren.functional cs cs'
      rw [keysAsc_eq_of_mem asc asc' (fun x => (mem x).trans (mem' x).symm)]
    | .flat al' lt' nl' _ _ _ hm' .., e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      have := mapMeta_kind bl (by omega) (by decide) (by decide) (some_eq_of hm hm')
      omega
    | .binary al' lt' b', e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      obtain ⟨st, ar, hs, ha, hd'⟩ := b'.hdr
      rcases hs with rfl | rfl <;> exact (hdr_clash hd hd' (by decide) (by decide) (by omega) (by omega) (by decide)).elim
    | .subBinary al' lt' _ _ _ _ hd' .., e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      exact (hdr_clash hd hd' (by decide) (by decide) (by omega) (by omega) (by decide)).elim
    | .tuple al' lt' ln' hd' _, e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      exact (hdr_clash hd hd' (by decide) (by decide) (by omega) (by omega) (by decide)).elim
    | .cons al' lt' .., e => absurd e (bv_ptr_class al lt al' lt' (by decide) (by decide) (by decide))
  | _, _, _, _, .flat al lt nl kl vl hd hm ks vs asc mem len, r', e =>
    match r', e with
    | .legacy ⟨o, r, rfl⟩, e => legacy_vs r (.flat al lt nl kl vl hd hm ks vs asc mem len) (by rw [e])
    | .flat al' lt' nl' kl' vl' hd' hm' ks' vs' asc' mem' len', e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      obtain rfl := mapMeta_inj (by omega) (by omega) (by decide) (some_eq_of hm hm')
      obtain rfl := ElemsRepr.functional ks ks' (by omega)
      obtain rfl := ElemsRepr.functional vs vs' (by omega)
      rw [keysAsc_eq_of_mem asc asc' (fun x => (mem x).trans (mem' x).symm)]
    | .hamt al' lt' bl' _ _ _ hm' .., e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      have := mapMeta_kind (by omega) bl' (by decide) (by decide) (some_eq_of hm hm')
      omega
    | .binary al' lt' b', e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      obtain ⟨st, ar, hs, ha, hd'⟩ := b'.hdr
      rcases hs with rfl | rfl <;> exact (hdr_clash hd hd' (by decide) (by decide) (by omega) (by omega) (by decide)).elim
    | .subBinary al' lt' _ _ _ _ hd' .., e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      exact (hdr_clash hd hd' (by decide) (by decide) (by omega) (by omega) (by decide)).elim
    | .tuple al' lt' ln' hd' _, e => by
      obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
      exact (hdr_clash hd hd' (by decide) (by decide) (by omega) (by omega) (by decide)).elim
    | .cons al' lt' .., e => absurd e (bv_ptr_class al lt al' lt' (by decide) (by decide) (by decide))
termination_by structural _ _ _ _ r => r

theorem ElemsRepr.functional {h : HeapView} :
    ∀ {a : Nat} {es es' : List FullVal}, ElemsRepr h a es → ElemsRepr h a es' →
      es.length = es'.length → es = es'
  | _, _, _, .nil, .nil, _ => rfl
  | _, _, _, .nil, .cons .., l => by simp at l
  | _, _, _, .cons .., .nil, l => by simp at l
  | _, _, _, .cons hw r rs, .cons hw' r' rs', l => by
    obtain rfl := some_eq_of hw hw'
    rw [FullRepr.functional' r r' rfl, ElemsRepr.functional rs rs' (by simpa using l)]
termination_by structural _ _ _ r => r

theorem HamtPairs.functional {h : HeapView} :
    ∀ {a : Nat} {bs bs' : List (FullVal × FullVal)}, HamtPairs h a bs → HamtPairs h a bs' →
      bs.length = bs'.length → bs = bs'
  | _, _, _, .nil, .nil, _ => rfl
  | _, _, _, .nil, .cons .., l => by simp at l
  | _, _, _, .cons .., .nil, l => by simp at l
  | _, _, _, .cons hk hv rk rv rs, .cons hk' hv' rk' rv' rs', l => by
    obtain rfl := some_eq_of hk hk'
    obtain rfl := some_eq_of hv hv'
    rw [FullRepr.functional' rk rk' rfl, FullRepr.functional' rv rv' rfl,
      HamtPairs.functional rs rs' (by simpa using l)]
termination_by structural _ _ _ r => r

theorem HamtChild.functional {h : HeapView} :
    ∀ {d d' : Nat} {w w' : UInt64} {bs bs' : List (FullVal × FullVal)}, HamtChild h d w bs →
      HamtChild h d' w' bs' → d = d' → w = w' → bs = bs'
  | _, _, _, _, _, _, .leaf al lt hk hv rk rv, c', _, e =>
    match c', e with
    | .leaf al' lt' hk' hv' rk' rv', e => by
      obtain rfl := ptr_inj al lt al' lt' (by decide) e
      obtain rfl := some_eq_of hk hk'
      obtain rfl := some_eq_of hv hv'
      rw [FullRepr.functional' rk rk' rfl, FullRepr.functional' rv rv' rfl]
    | .inner _ al' lt' .., e => absurd e (uptr_ne al lt al' lt')
    | .coll _ al' lt' .., e => absurd e (uptr_ne al lt al' lt')
  | _, _, _, _, _, _, .inner dl al lt bl bn cl hd hm cs, c', ed, e =>
    match c', e with
    | .leaf al' lt' .., e => absurd e.symm (uptr_ne al' lt' al lt)
    | .inner dl' al' lt' bl' bn' cl' hd' hm' cs', e => by
      obtain rfl := ptr_inj al lt al' lt' (by decide) e
      obtain rfl := ed
      obtain rfl := mapMeta_inj bl bl' (by decide) (some_eq_of hm hm')
      exact HamtChildren.functional cs cs'
    | .coll dl' .., _ => absurd dl' (by omega)
  | _, _, _, _, _, _, .coll dl al lt l2 lb hd hm ps, c', ed, e =>
    match c', e with
    | .leaf al' lt' .., e => absurd e.symm (uptr_ne al' lt' al lt)
    | .inner dl' .., _ => absurd dl' (by omega)
    | .coll dl' al' lt' l2' lb' hd' hm' ps', e => by
      obtain rfl := ptr_inj al lt al' lt' (by decide) e
      obtain ⟨-, hn⟩ := hdr_same hd hd' (by decide) (by decide) (by omega) (by omega)
      exact HamtPairs.functional ps ps' (by omega)
termination_by structural _ _ _ _ _ _ c => c

theorem HamtChildren.functional {h : HeapView} :
    ∀ {d bm a c c' : Nat} {bs bs' : List (FullVal × FullVal)}, HamtChildren h d bm a c bs →
      HamtChildren h d bm a c' bs' → bs = bs'
  | _, _, _, _, _, _, _, .nil, .nil => rfl
  | _, _, _, _, _, _, _, .nil, .cons lb .. => absurd lb lowBit_ne_zero
  | _, _, _, _, _, _, _, .cons lb .., .nil => absurd lb lowBit_ne_zero
  | _, _, _, _, _, _, _, .cons lb hw ch _ rest, .cons lb' hw' ch' _ rest' => by
    obtain rfl := lowBit_unique lb lb'
    obtain rfl := some_eq_of hw hw'
    rw [HamtChild.functional ch ch' rfl rfl, HamtChildren.functional rest rest']
termination_by structural _ _ _ _ _ _ _ r => r


end

/-- **Functionality.** A word represents at most one value in a given heap view. -/
theorem FullRepr.functional {h : HeapView} {w : BitVec 64} {v v' : FullVal}
    (r : FullRepr h w v) (r' : FullRepr h w v') : v = v' :=
  FullRepr.functional' r r' rfl

theorem wordU_theNonValue : wordU (BitVec.ofNat 64 0x13) = termTheNonValue := by decide

/-- `THE_NON_VALUE` represents no value. -/
theorem FullRepr.not_nonValue {h : HeapView} {v : FullVal} :
    ¬ FullRepr h (BitVec.ofNat 64 0x13) v := by
  suffices ∀ w, FullRepr h w v → w ≠ BitVec.ofNat 64 0x13 from fun r => this _ r rfl
  intro w r e
  cases r with
  | legacy r =>
    obtain ⟨o, ro, -⟩ := r
    exact ro.ne_theNonValue (by rw [e]; exact wordU_theNonValue)
  | binary al lt | subBinary al lt | tuple al lt | flat al lt | hamt al lt =>
    have := congrArg BitVec.toNat e
    rw [bv_ptr_toNat al lt (by decide)] at this
    simp at this; omega
  | cons al lt =>
    have := congrArg BitVec.toNat e
    rw [bv_ptr_toNat al lt (by decide)] at this
    simp at this; omega

theorem FullRepr.not_theNonValue {h : HeapView} {v : FullVal} :
    ¬ FullRepr h MachEv.theNonValue v :=
  FullRepr.not_nonValue

namespace MachEv

variable {W : Type}

/-- The heap view only reads machine memory, the process part and the heap register. -/
theorem heapView_congr {arch : Arch} {prog : Prog} {s s' : State W}
    (mem : s'.m.mem = s.m.mem) (proc : s'.proc = s.proc)
    (heap : s'.m.regs arch.heapReg = s.m.regs arch.heapReg) :
    heapView arch prog s' = heapView arch prog s := by
  unfold heapView
  rw [mem, proc, heap]

/-- A store of 8 bytes at `a` that does not wrap around the address space and lies either
entirely below the young generation (`a + 8 ≤ youngLo`) or at or above the heap register
(`heap reg ≤ a`) misses every young word `[b, b + 8)` with `youngLo ≤ b` and
`b + 8 ≤ heap reg`, so it leaves the heap view unchanged. -/
theorem heapView_write_outside {arch : Arch} {prog : Prog} {s s' : State W} {a w : BitVec 64}
    (mem : s'.m.mem = s.m.mem.write64 a w) (proc : s'.proc = s.proc)
    (heap : s'.m.regs arch.heapReg = s.m.regs arch.heapReg)
    (noWrap : a.toNat + 8 ≤ 2 ^ 64)
    (outside : a.toNat + 8 ≤ s.proc.youngLo.toNat ∨
      (s.m.regs arch.heapReg).toNat ≤ a.toNat) :
    heapView arch prog s' = heapView arch prog s := by
  unfold heapView
  rw [proc, heap]
  congr 1
  funext b
  by_cases hin : s.proc.youngLo.toNat ≤ b ∧ b + 8 ≤ (s.m.regs arch.heapReg).toNat
  · rw [if_pos hin, if_pos hin]
    unfold Memory.words
    rw [mem]
    by_cases hb : b % 8 = 0 ∧ b < 2 ^ 64
    · rw [if_pos hb, if_pos hb]
      have far : Far (BitVec.ofNat 64 b) a := by
        unfold Far
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb.2]
        have := a.isLt
        constructor <;> omega
      rw [read64_write64_far _ _ _ _ far]
    · rw [if_neg hb, if_neg hb]
  · rw [if_neg hin, if_neg hin]

end MachEv

end BeamcProofs.Sim
