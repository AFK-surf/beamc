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

/-- A legacy list pointer is a cons cell. -/
theorem _root_.BeamcProofs.Spec.RefinesVal.list_cell {m : Mem} {w : UInt64} {v : Val}
    (r : RefinesVal m w v) {p : Nat} (al : p % 8 = 0) (lt : p < 2 ^ 64)
    (e : w = UInt64.ofNat (p + 1)) : isCell (FullVal.ofVal v) = true := by
  have c := congrArg wordClass e
  rw [wordClass_list al lt] at c
  cases r with
  | small => rw [wordClass_small] at c; omega
  | atom ha => rw [wordClass_atom ha] at c; omega
  | nil => rw [wordClass_nil] at c; omega
  | pid hn => rw [wordClass_pid hn] at c; omega
  | cons => rfl
  | tuple al' lt' => rw [wordClass_boxed al' lt'] at c; omega
  | float al' lt' => rw [wordClass_boxed al' lt'] at c; omega
  | bignum al' lt' => rw [wordClass_boxed al' lt'] at c; omega

/-- A legacy boxed word that is no cell points at a float or bignum header. -/
theorem _root_.BeamcProofs.Spec.RefinesVal.boxed_leaf {m : Mem} {w : UInt64} {v : Val}
    (r : RefinesVal m w v) {p : Nat} (al : p % 8 = 0) (lt : p < 2 ^ 64)
    (e : w = UInt64.ofNat (p + 2)) (hc : isCell (FullVal.ofVal v) = false) :
    ∃ st ar, (st = hdrFloat ∨ st = hdrBignumPos ∨ st = hdrBignumNeg) ∧
      ar < 2 ^ 58 ∧ m p = some (makeHeader st ar) := by
  have c := congrArg wordClass e
  rw [wordClass_boxed al lt] at c
  cases r with
  | small => rw [wordClass_small] at c; omega
  | atom ha => rw [wordClass_atom ha] at c; omega
  | nil => rw [wordClass_nil] at c; omega
  | pid hn => rw [wordClass_pid hn] at c; omega
  | cons al' lt' => rw [wordClass_list al' lt'] at c; omega
  | tuple => simp [FullVal.ofVal, isCell] at hc
  | float al' lt' hd =>
    obtain rfl := ptr_inj al' lt' al lt (by decide) e
    exact ⟨_, _, .inl rfl, by decide, hd⟩
  | bignum al' lt' _ ln hd =>
    obtain rfl := ptr_inj al' lt' al lt (by decide) e
    refine ⟨_, _, ?_, ln, hd⟩
    split <;> simp

theorem hdr_tuple_ne_leaf {st n ar : Nat}
    (hs : st = hdrFloat ∨ st = hdrBignumPos ∨ st = hdrBignumNeg) (hn : n < 2 ^ 58)
    (ha : ar < 2 ^ 58) : makeHeader hdrTuple n ≠ makeHeader st ar := by
  intro e
  have := (makeHeader_injective (by decide) (by rcases hs with rfl | rfl | rfl <;> decide) hn ha
    e).1
  rcases hs with rfl | rfl | rfl <;> simp [hdrTuple, hdrFloat, hdrBignumPos, hdrBignumNeg] at this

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

/-- Words tagged `p + j` and `q + k` with different tags differ. -/
theorem bv_tag_ne {p q j k : Nat} (al : p % 8 = 0) (lt : p < 2 ^ 64) (ql : q % 8 = 0)
    (qt : q < 2 ^ 64) (hj : j < 8) (hk : k < 8) (ne : j ≠ k) :
    BitVec.ofNat 64 (p + j) ≠ BitVec.ofNat 64 (q + k) := by
  intro e
  have := congrArg BitVec.toNat e
  rw [bv_ptr_toNat al lt hj, bv_ptr_toNat ql qt hk] at this
  omega

/-- A closure header is no other boxed header. -/
theorem hdr_fun_ne {st ar n : Nat} (hs : st ≠ hdrFun) (hst : st < 64) (ha : ar < 2 ^ 58)
    (hn : n < 2 ^ 58) : makeHeader hdrFun n ≠ makeHeader st ar := by
  intro e
  exact hs (makeHeader_injective (by decide) hst hn ha e).1.symm

/-- Two `u32`s packed little-endian in one word. -/
theorem packed_inj {a b c d : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32)
    (hd : d < 2 ^ 32) (e : UInt64.ofNat (a + b * 2 ^ 32) = UInt64.ofNat (c + d * 2 ^ 32)) :
    a = c ∧ b = d := by
  have := uint64_ofNat_inj (by omega) (by omega) e
  omega

/-- An export-fun header is no other boxed header. -/
theorem hdr_export_ne {st ar : Nat} (hs : st ≠ hdrExport) (hst : st < 64) (ha : ar < 2 ^ 58) :
    makeHeader hdrExport 3 ≠ makeHeader st ar := by
  intro e
  exact hs (makeHeader_injective (by decide) hst (by decide) ha e).1.symm

/-- Two headers with different subtags differ. -/
theorem hdr_sub_ne {s s' a a' : Nat} (hs : s ≠ s') (h1 : s < 64) (h2 : s' < 64) (ha : a < 2 ^ 58)
    (ha' : a' < 2 ^ 58) : makeHeader s a ≠ makeHeader s' a' :=
  fun e => hs (makeHeader_injective h1 h2 ha ha' e).1

theorem bv_port_toNat {n : Nat} (hn : n < 2 ^ 58) : (BitVec.ofNat 64 (n * 64 + 7)).toNat = n * 64 + 7 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem wordU_port {n : Nat} (hn : n < 2 ^ 58) :
    wordU (BitVec.ofNat 64 (n * 64 + 7)) = encodePort n := by
  unfold wordU encodePort; rw [bv_port_toNat hn]

/-- A port word is no pointer. -/
theorem port_ne_ptr {n p k : Nat} (hn : n < 2 ^ 58) (al : p % 8 = 0) (lt : p < 2 ^ 64) (hk : k < 3) :
    BitVec.ofNat 64 (n * 64 + 7) ≠ BitVec.ofNat 64 (p + k) := by
  intro e
  have := congrArg BitVec.toNat e
  rw [bv_port_toNat hn, bv_ptr_toNat al lt (by omega)] at this
  omega

/-- No legacy encoding is a port word (immediate-2 sub-tag `0x07`). -/
theorem _root_.BeamcProofs.Spec.RefinesVal.wordClass_ne_port {m : Mem} {w : UInt64} {v : Val}
    (r : RefinesVal m w v) : wordClass w ≠ 0x07 := by
  cases r with
  | small => rw [wordClass_small]; decide
  | atom ha => rw [wordClass_atom ha]; decide
  | nil => rw [wordClass_nil]; decide
  | pid hn => rw [wordClass_pid hn]; decide
  | cons al lt => rw [wordClass_list al lt]; decide
  | tuple al lt => rw [wordClass_boxed al lt]; decide
  | float al lt => rw [wordClass_boxed al lt]; decide
  | bignum al lt => rw [wordClass_boxed al lt]; decide

theorem arity_fixnum {n : Nat} (h : n < 256) : IsFixnum (n : Int) := by
  unfold IsFixnum fixMin fixMax; omega

theorem encodeAtom_inj {m m' : Nat} (hm : m < 2 ^ 57) (hm' : m' < 2 ^ 57)
    (e : encodeAtom m = encodeAtom m') : m = m' := by
  have := uint64_ofNat_inj (by omega) (by omega) e
  omega

theorem hdr_map_ne {st ar ar' : Nat} (hs : st < 64) (ne : st ≠ hdrMap) (ha : ar < 2 ^ 58)
    (ha' : ar' < 2 ^ 58) : makeHeader hdrMap ar ≠ makeHeader st ar' := by
  intro e
  exact ne (makeHeader_injective (by decide) hs ha ha' e).1.symm

/-- Two small-integer words (the map `meta` word) are equal only for equal integers. -/
theorem small_word_inj {a b : Int} (ha : 0 ≤ a ∧ a < 2 ^ 58) (hb : 0 ≤ b ∧ b < 2 ^ 58)
    (e : encodeSmall a = encodeSmall b) : a = b :=
  encodeSmall_inj (by constructor <;> simp only [fixMin, fixMax] <;> omega)
    (by constructor <;> simp only [fixMin, fixMax] <;> omega) e

/-- Two child words of a HAMT node: a cons leaf `q + 1` and a boxed node `q' + 2` differ. -/
theorem leaf_ne_node {q q' : Nat} (al : q % 8 = 0) (lt : q < 2 ^ 64) (al' : q' % 8 = 0)
    (lt' : q' < 2 ^ 64) : UInt64.ofNat (q + 1) ≠ UInt64.ofNat (q' + 2) := by
  intro e
  have := uint64_ofNat_inj (by omega) (by omega) e
  omega

/-- A boxed entity has a reference, resource or external-identity header. -/
theorem EntityAt.hdr {h : HeapView} {p : Nat} {v : FullVal} (e : EntityAt h p v) :
    ∃ st ar, (st = hdrRef ∨ st = hdrResourceBin ∨ st = hdrExtRef ∨ st = hdrExtPid ∨
      st = hdrExtPort) ∧ ar < 2 ^ 58 ∧ h.stable p = some (makeHeader st ar) := by
  cases e with
  | ref2 hd => exact ⟨_, _, .inl rfl, by decide, hd⟩
  | ref4 hd => exact ⟨_, _, .inl rfl, by decide, hd⟩
  | resource hd => exact ⟨_, _, .inr (.inl rfl), by decide, hd⟩
  | extRef _ n5 hd => exact ⟨_, _, .inr (.inr (.inl rfl)), by omega, hd⟩
  | extPid hd => exact ⟨_, _, .inr (.inr (.inr (.inl rfl))), by decide, hd⟩
  | extPort hd => exact ⟨_, _, .inr (.inr (.inr (.inr rfl))), by decide, hd⟩

/-- Distinct `u32`s as smalls are distinct words. -/
theorem map_encodeSmall_inj :
    ∀ {ws ws' : List Nat}, (∀ w ∈ ws, w < 2 ^ 32) → (∀ w ∈ ws', w < 2 ^ 32) →
      ws.map (fun w => encodeSmall w) = ws'.map (fun w => encodeSmall w) → ws = ws'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e => by simp at e
  | _ :: _, [], _, _, e => by simp at e
  | a :: xs, b :: ys, ha, hb, e => by
    injection e with e1 e2
    have h1 := ha a (by simp)
    have h2 := hb b (by simp)
    have hab := small_word_inj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e1
    have hab' : a = b := by omega
    subst hab'
    rw [map_encodeSmall_inj (fun w hw => ha w (by simp [hw])) (fun w hw => hb w (by simp [hw])) e2]

/-- The id word of an external pid or port (a small or a one-limb bignum) holds one integer. -/
theorem legacy_int_functional {m : Mem} {w : UInt64} {a b : Nat}
    (ra : RefinesLegacyWord m w (.int a)) (rb : RefinesLegacyWord m w (.int b)) : a = b := by
  obtain ⟨o, ro, eo⟩ := ra
  obtain ⟨o', ro', eo'⟩ := rb
  obtain rfl := RefinesVal.functional ro ro' rfl
  rw [eo] at eo'
  have := FullVal.int.inj eo'
  omega

/-- **One entity per object.** The layouts are told apart by their headers; within a layout the
identity words determine the value. -/
theorem EntityAt.functional {h : HeapView} {p : Nat} {v v' : FullVal} (e : EntityAt h p v)
    (e' : EntityAt h p v') : v = v' := by
  cases e with
  | ref2 hd il hi =>
    cases e' with
    | ref2 hd' il' hi' => obtain rfl := uint64_ofNat_inj il il' (some_eq_of hi hi'); rfl
    | ref4 hd' => exact absurd (some_eq_of hd hd') (by decide)
    | resource hd' => exact absurd (some_eq_of hd hd') (by decide)
    | extRef _ n5 hd' => exact absurd (some_eq_of hd hd') (hdr_sub_ne (by decide) (by decide) (by decide) (by decide) (by omega))
    | extPid hd' => exact absurd (some_eq_of hd hd') (by decide)
    | extPort hd' => exact absurd (some_eq_of hd hd') (by decide)
  | ref4 hd l1 h1 _ l2 h2 l3 n1 n5 h3 =>
    cases e' with
    | ref2 hd' => exact absurd (some_eq_of hd hd') (by decide)
    | ref4 hd' l1' h1' _ l2' h2' l3' n1' n5' h3' =>
      obtain rfl := uint64_ofNat_inj l1 l1' (some_eq_of h1 h1')
      obtain rfl := uint64_ofNat_inj l2 l2' (some_eq_of h2 h2')
      obtain ⟨rfl, rfl⟩ := packed_inj l3 (by omega) l3' (by omega) (some_eq_of h3 h3')
      rfl
    | resource hd' => exact absurd (some_eq_of hd hd') (by decide)
    | extRef _ n5' hd' => exact absurd (some_eq_of hd hd') (hdr_sub_ne (by decide) (by decide) (by decide) (by decide) (by omega))
    | extPid hd' => exact absurd (some_eq_of hd hd') (by decide)
    | extPort hd' => exact absurd (some_eq_of hd hd') (by decide)
  | resource hd ol ho _ rl hr =>
    cases e' with
    | ref2 hd' => exact absurd (some_eq_of hd hd') (by decide)
    | ref4 hd' => exact absurd (some_eq_of hd hd') (by decide)
    | resource hd' ol' ho' _ rl' hr' =>
      obtain rfl := uint64_ofNat_inj ol ol' (some_eq_of ho ho')
      obtain rfl := uint64_ofNat_inj rl rl' (some_eq_of hr hr')
      rfl
    | extRef _ n5 hd' => exact absurd (some_eq_of hd hd') (hdr_sub_ne (by decide) (by decide) (by decide) (by decide) (by omega))
    | extPid hd' => exact absurd (some_eq_of hd hd') (by decide)
    | extPort hd' => exact absurd (some_eq_of hd hd') (by decide)
  | @extRef m c ws n1 n5 hd ml hm cl hc wl ws1 =>
    cases e' with
    | ref2 hd' => exact absurd (some_eq_of hd' hd) (hdr_sub_ne (by decide) (by decide) (by decide) (by decide) (by omega))
    | ref4 hd' => exact absurd (some_eq_of hd' hd) (hdr_sub_ne (by decide) (by decide) (by decide) (by decide) (by omega))
    | resource hd' => exact absurd (some_eq_of hd' hd) (hdr_sub_ne (by decide) (by decide) (by decide) (by decide) (by omega))
    | @extRef m' c' ws' n1' n5' hd' ml' hm' cl' hc' wl' ws1' =>
      have hl := Nat.add_left_cancel
        (makeHeader_injective (by decide) (by decide) (by omega) (by omega) (some_eq_of hd hd')).2
      obtain rfl := encodeAtom_inj ml ml' (some_eq_of hm hm')
      have hcc := small_word_inj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (some_eq_of hc hc')
      have hcc' : c = c' := by omega
      subst hcc'
      obtain rfl := map_encodeSmall_inj wl wl' (WordsAt.functional (by simp [hl]) ws1 ws1')
      rfl
    | extPid hd' => exact absurd (some_eq_of hd' hd) (hdr_sub_ne (by decide) (by decide) (by decide) (by decide) (by omega))
    | extPort hd' => exact absurd (some_eq_of hd' hd) (hdr_sub_ne (by decide) (by decide) (by decide) (by decide) (by omega))
  | @extPid m c id iw hd ml hm il hi ri cl hc =>
    cases e' with
    | ref2 hd' => exact absurd (some_eq_of hd hd') (by decide)
    | ref4 hd' => exact absurd (some_eq_of hd hd') (by decide)
    | resource hd' => exact absurd (some_eq_of hd hd') (by decide)
    | extRef _ n5 hd' => exact absurd (some_eq_of hd hd') (hdr_sub_ne (by decide) (by decide) (by decide) (by decide) (by omega))
    | @extPid m' c' id' iw' hd' ml' hm' il' hi' ri' cl' hc' =>
      obtain rfl := encodeAtom_inj ml ml' (some_eq_of hm hm')
      have hcc := small_word_inj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (some_eq_of hc hc')
      have hcc' : c = c' := by omega
      subst hcc'
      obtain rfl := some_eq_of hi hi'
      obtain rfl := legacy_int_functional ri ri'
      rfl
    | extPort hd' => exact absurd (some_eq_of hd hd') (by decide)
  | @extPort m c id iw hd ml hm il hi ri cl hc =>
    cases e' with
    | ref2 hd' => exact absurd (some_eq_of hd hd') (by decide)
    | ref4 hd' => exact absurd (some_eq_of hd hd') (by decide)
    | resource hd' => exact absurd (some_eq_of hd hd') (by decide)
    | extRef _ n5 hd' => exact absurd (some_eq_of hd hd') (hdr_sub_ne (by decide) (by decide) (by decide) (by decide) (by omega))
    | extPid hd' => exact absurd (some_eq_of hd hd') (by decide)
    | @extPort m' c' id' iw' hd' ml' hm' il' hi' ri' cl' hc' =>
      obtain rfl := encodeAtom_inj ml ml' (some_eq_of hm hm')
      have hcc := small_word_inj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (some_eq_of hc hc')
      have hcc' : c = c' := by omega
      subst hcc'
      obtain rfl := some_eq_of hi hi'
      obtain rfl := legacy_int_functional ri ri'
      rfl

mutual
theorem FullRepr.functional' {h : HeapView} :
    ∀ {w w' : BitVec 64} {v v' : FullVal}, FullRepr h w v → FullRepr h w' v' → w = w' → v = v'
  | _, _, _, _, .legacy r _, .legacy r' _, e => by
    subst e
    obtain ⟨o, ro, rfl⟩ := r
    obtain ⟨o', ro', rfl⟩ := r'
    rw [RefinesVal.functional ro ro' rfl]
  | _, _, _, _, .legacy r _, .binary al lt b, e => by
    obtain ⟨o, ro, -⟩ := r
    obtain ⟨st, ar, hs, ha, hd⟩ := ro.boxed_hdr al lt (by rw [e, wordU_ptr al lt (by decide)])
    obtain ⟨st', ar', hs', ha', hd'⟩ := b.hdr
    exact absurd (some_eq_of hd hd')
      (hdr_legacy_ne_bin hs (hs'.elim .inl (.inr ∘ .inl)) ha ha')
  | _, _, _, _, .legacy r _, .subBinary al lt _ _ _ _ hd' .., e => by
    obtain ⟨o, ro, -⟩ := r
    obtain ⟨st, ar, hs, ha, hd⟩ := ro.boxed_hdr al lt (by rw [e, wordU_ptr al lt (by decide)])
    exact absurd (some_eq_of hd hd') (hdr_legacy_ne_bin hs (.inr (.inr rfl)) ha (by decide))
  | _, _, _, _, .binary al lt b, .legacy r _, e => by
    obtain ⟨o, ro, -⟩ := r
    obtain ⟨st, ar, hs, ha, hd⟩ := ro.boxed_hdr al lt (by rw [← e, wordU_ptr al lt (by decide)])
    obtain ⟨st', ar', hs', ha', hd'⟩ := b.hdr
    exact absurd (some_eq_of hd hd')
      (hdr_legacy_ne_bin hs (hs'.elim .inl (.inr ∘ .inl)) ha ha')
  | _, _, _, _, .subBinary al lt _ _ _ _ hd' .., .legacy r _, e => by
    obtain ⟨o, ro, -⟩ := r
    obtain ⟨st, ar, hs, ha, hd⟩ := ro.boxed_hdr al lt (by rw [← e, wordU_ptr al lt (by decide)])
    exact absurd (some_eq_of hd hd') (hdr_legacy_ne_bin hs (.inr (.inr rfl)) ha (by decide))
  | _, _, _, _, .binary al lt b, .binary al' lt' b', e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    rw [b.functional b']
  | _, _, _, _, .binary al lt b, .subBinary al' lt' _ _ _ _ hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd⟩ := b.hdr
    exact absurd (some_eq_of hd hd') (hdr_root_ne_sub hs ha)
  | _, _, _, _, .subBinary al lt _ _ _ _ hd .., .binary al' lt' b', e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd'⟩ := b'.hdr
    exact absurd (some_eq_of hd' hd) (hdr_root_ne_sub hs ha)
  | _, _, _, _, .subBinary al lt ql qt sz of _ hs ho hq b ex,
      .subBinary al' lt' ql' qt' sz' of' _ hs' ho' hq' b' ex', e => by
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
  -- The cells of a list or tuple, any representation.
  | _, _, _, _, .cons al lt hh ht rh rt, .cons al' lt' hh' ht' rh' rt', e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain rfl := some_eq_of hh hh'
    obtain rfl := some_eq_of ht ht'
    rw [FullRepr.functional' rh rh' rfl, FullRepr.functional' rt rt' rfl]
  | _, _, _, _, .tuple al lt ln hd es, .tuple al' lt' ln' hd' es', e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    have hl := (makeHeader_injective (by decide) (by decide) ln ln' (some_eq_of hd hd')).2
    rw [FullReprElems.functional' es es' rfl hl]
  | _, _, _, _, .cons al lt .., .tuple al' lt' .., e =>
    absurd e (bv_tag_ne al lt al' lt' (by decide) (by decide) (by decide))
  | _, _, _, _, .tuple al lt .., .cons al' lt' .., e =>
    absurd e (bv_tag_ne al lt al' lt' (by decide) (by decide) (by decide))
  | _, _, _, _, .cons al lt .., .binary al' lt' _, e =>
    absurd e (bv_tag_ne al lt al' lt' (by decide) (by decide) (by decide))
  | _, _, _, _, .binary al lt _, .cons al' lt' .., e =>
    absurd e (bv_tag_ne al lt al' lt' (by decide) (by decide) (by decide))
  | _, _, _, _, .cons al lt .., .subBinary al' lt' .., e =>
    absurd e (bv_tag_ne al lt al' lt' (by decide) (by decide) (by decide))
  | _, _, _, _, .subBinary al lt .., .cons al' lt' .., e =>
    absurd e (bv_tag_ne al lt al' lt' (by decide) (by decide) (by decide))
  | _, _, _, _, .tuple al lt ln hd _, .binary al' lt' b, e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st', ar', hs', ha', hd'⟩ := b.hdr
    exact absurd (some_eq_of hd hd') (hdr_legacy_ne_bin (.inl rfl) (hs'.elim .inl (.inr ∘ .inl)) ln ha')
  | _, _, _, _, .binary al lt b, .tuple al' lt' ln hd _, e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st', ar', hs', ha', hd'⟩ := b.hdr
    exact absurd (some_eq_of hd hd') (hdr_legacy_ne_bin (.inl rfl) (hs'.elim .inl (.inr ∘ .inl)) ln ha')
  | _, _, _, _, .tuple al lt ln hd _, .subBinary al' lt' _ _ _ _ hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_legacy_ne_bin (.inl rfl) (.inr (.inr rfl)) ln (by decide))
  | _, _, _, _, .subBinary al lt _ _ _ _ hd' .., .tuple al' lt' ln hd _, e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_legacy_ne_bin (.inl rfl) (.inr (.inr rfl)) ln (by decide))
  -- A legacy leaf is no cell.
  | _, _, _, _, .legacy r hc, .cons al lt .., e => by
    obtain ⟨o, ro, rfl⟩ := r
    exact absurd (ro.list_cell al lt (by rw [e, wordU_ptr al lt (by decide)])) (by simp [hc])
  | _, _, _, _, .cons al lt .., .legacy r hc, e => by
    obtain ⟨o, ro, rfl⟩ := r
    exact absurd (ro.list_cell al lt (by rw [← e, wordU_ptr al lt (by decide)])) (by simp [hc])
  | _, _, _, _, .legacy r hc, .tuple al lt ln hd _, e => by
    obtain ⟨o, ro, rfl⟩ := r
    obtain ⟨st, ar, hs, ha, hd'⟩ := ro.boxed_leaf al lt (by rw [e, wordU_ptr al lt (by decide)]) hc
    exact absurd (some_eq_of hd hd') (hdr_tuple_ne_leaf hs ln ha)
  | _, _, _, _, .tuple al lt ln hd _, .legacy r hc, e => by
    obtain ⟨o, ro, rfl⟩ := r
    obtain ⟨st, ar, hs, ha, hd'⟩ := ro.boxed_leaf al lt (by rw [← e, wordU_ptr al lt (by decide)]) hc
    exact absurd (some_eq_of hd hd') (hdr_tuple_ne_leaf hs ln ha)
  -- Maps.
  | _, _, _, _, .flatMap al lt ln kl vl hd hm ks vs _ _, .flatMap al' lt' ln' kl' vl' hd' hm' ks' vs' _ _, e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    have hn := (makeHeader_injective (by decide) (by decide) (by omega) (by omega) (some_eq_of hd hd')).2
    rw [FullReprElems.functional' ks ks' rfl (by omega), FullReprElems.functional' vs vs' (by omega) (by omega)]
  | _, _, _, _, .hamtMap al lt bm cl el hd hm hs ks _, .hamtMap al' lt' bm' cl' el' hd' hm' hs' ks' _, e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    have hn := (makeHeader_injective (by decide) (by decide) (by omega) (by omega) (some_eq_of hd hd')).2
    rw [HamtKids.functional' ks ks' (by omega)]
  | _, _, _, _, .flatMap al lt ln kl vl hd hm .., .hamtMap al' lt' bm' cl' el' hd' hm' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    have := small_word_inj (by omega) (by omega) (some_eq_of hm hm')
    omega
  | _, _, _, _, .hamtMap al lt bm cl el hd hm .., .flatMap al' lt' ln' kl' vl' hd' hm' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    have := small_word_inj (by omega) (by omega) (some_eq_of hm hm')
    omega
  | _, _, _, _, .flatMap al lt ln kl vl hd .., .legacy r _, e => by
    obtain ⟨o, ro, -⟩ := r
    obtain ⟨st, ar, hs, ha, hd'⟩ := ro.boxed_hdr al lt (by rw [← e, wordU_ptr al lt (by decide)])
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by rcases hs with rfl | rfl | rfl | rfl <;> decide)
      (by rcases hs with rfl | rfl | rfl | rfl <;> decide) (by omega) ha)
  | _, _, _, _, .legacy r _, .flatMap al lt ln kl vl hd .., e => by
    obtain ⟨o, ro, -⟩ := r
    obtain ⟨st, ar, hs, ha, hd'⟩ := ro.boxed_hdr al lt (by rw [e, wordU_ptr al lt (by decide)])
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by rcases hs with rfl | rfl | rfl | rfl <;> decide)
      (by rcases hs with rfl | rfl | rfl | rfl <;> decide) (by omega) ha)
  | _, _, _, _, .flatMap al lt ln kl vl hd .., .binary al' lt' b, e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd'⟩ := b.hdr
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by rcases hs with rfl | rfl <;> decide)
      (by rcases hs with rfl | rfl <;> decide) (by omega) ha)
  | _, _, _, _, .binary al' lt' b, .flatMap al lt ln kl vl hd .., e => by
    obtain rfl := bv_ptr_inj al' lt' al lt (by decide) e
    obtain ⟨st, ar, hs, ha, hd'⟩ := b.hdr
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by rcases hs with rfl | rfl <;> decide)
      (by rcases hs with rfl | rfl <;> decide) (by omega) ha)
  | _, _, _, _, .flatMap al lt ln kl vl hd .., .subBinary al' lt' _ _ _ _ hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by decide) (by decide) (by omega) (by decide))
  | _, _, _, _, .subBinary al' lt' _ _ _ _ hd' .., .flatMap al lt ln kl vl hd .., e => by
    obtain rfl := bv_ptr_inj al' lt' al lt (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by decide) (by decide) (by omega) (by decide))
  | _, _, _, _, .flatMap al lt ln kl vl hd .., .tuple al' lt' ln' hd' _, e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by decide) (by decide) (by omega) ln')
  | _, _, _, _, .tuple al' lt' ln' hd' _, .flatMap al lt ln kl vl hd .., e => by
    obtain rfl := bv_ptr_inj al' lt' al lt (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by decide) (by decide) (by omega) ln')
  | _, _, _, _, .flatMap al lt ln kl vl hd .., .cons al' lt' .., e =>
    absurd e (bv_tag_ne al lt al' lt' (by decide) (by decide) (by decide))
  | _, _, _, _, .cons al' lt' .., .flatMap al lt ln kl vl hd .., e =>
    absurd e (bv_tag_ne al' lt' al lt (by decide) (by decide) (by decide))
  | _, _, _, _, .hamtMap al lt bm cl el hd .., .legacy r _, e => by
    obtain ⟨o, ro, -⟩ := r
    obtain ⟨st, ar, hs, ha, hd'⟩ := ro.boxed_hdr al lt (by rw [← e, wordU_ptr al lt (by decide)])
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by rcases hs with rfl | rfl | rfl | rfl <;> decide)
      (by rcases hs with rfl | rfl | rfl | rfl <;> decide) (by omega) ha)
  | _, _, _, _, .legacy r _, .hamtMap al lt bm cl el hd .., e => by
    obtain ⟨o, ro, -⟩ := r
    obtain ⟨st, ar, hs, ha, hd'⟩ := ro.boxed_hdr al lt (by rw [e, wordU_ptr al lt (by decide)])
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by rcases hs with rfl | rfl | rfl | rfl <;> decide)
      (by rcases hs with rfl | rfl | rfl | rfl <;> decide) (by omega) ha)
  | _, _, _, _, .hamtMap al lt bm cl el hd .., .binary al' lt' b, e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd'⟩ := b.hdr
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by rcases hs with rfl | rfl <;> decide)
      (by rcases hs with rfl | rfl <;> decide) (by omega) ha)
  | _, _, _, _, .binary al' lt' b, .hamtMap al lt bm cl el hd .., e => by
    obtain rfl := bv_ptr_inj al' lt' al lt (by decide) e
    obtain ⟨st, ar, hs, ha, hd'⟩ := b.hdr
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by rcases hs with rfl | rfl <;> decide)
      (by rcases hs with rfl | rfl <;> decide) (by omega) ha)
  | _, _, _, _, .hamtMap al lt bm cl el hd .., .subBinary al' lt' _ _ _ _ hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by decide) (by decide) (by omega) (by decide))
  | _, _, _, _, .subBinary al' lt' _ _ _ _ hd' .., .hamtMap al lt bm cl el hd .., e => by
    obtain rfl := bv_ptr_inj al' lt' al lt (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by decide) (by decide) (by omega) (by decide))
  | _, _, _, _, .hamtMap al lt bm cl el hd .., .tuple al' lt' ln' hd' _, e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by decide) (by decide) (by omega) ln')
  | _, _, _, _, .tuple al' lt' ln' hd' _, .hamtMap al lt bm cl el hd .., e => by
    obtain rfl := bv_ptr_inj al' lt' al lt (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by decide) (by decide) (by omega) ln')
  | _, _, _, _, .hamtMap al lt bm cl el hd .., .cons al' lt' .., e =>
    absurd e (bv_tag_ne al lt al' lt' (by decide) (by decide) (by decide))
  | _, _, _, _, .cons al' lt' .., .hamtMap al lt bm cl el hd .., e =>
    absurd e (bv_tag_ne al' lt' al lt (by decide) (by decide) (by decide))

  -- A closure: its header is no other boxed header, its tag no cons tag.
  | _, _, _, _, .closure al lt ln hd fl hf ml hm ar ha ix hh hx _ _ cs,
      .closure al' lt' ln' hd' fl' hf' ml' hm' ar' ha' ix' hh' hx' _ _ cs', e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain rfl := uint64_ofNat_inj fl fl' (some_eq_of hf hf')
    obtain rfl := encodeAtom_inj ml ml' (some_eq_of hm hm')
    obtain ⟨rfl, hl⟩ := packed_inj ar (by omega) ar' (by omega) (some_eq_of ha ha')
    obtain ⟨rfl, -⟩ := packed_inj ix hh ix' hh' (some_eq_of hx hx')
    rw [FullReprElems.functional' cs cs' rfl hl]
  | _, _, _, _, .closure al lt ln hd .., .tuple al' lt' ln' hd' _, e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_fun_ne (by decide) (by decide) ln' (by omega))
  | _, _, _, _, .tuple al lt ln hd _, .closure al' lt' ln' hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd' hd) (hdr_fun_ne (by decide) (by decide) ln (by omega))
  | _, _, _, _, .closure al lt ln hd .., .binary al' lt' b, e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd'⟩ := b.hdr
    exact absurd (some_eq_of hd hd')
      (hdr_fun_ne (by rcases hs with rfl | rfl <;> decide) (by rcases hs with rfl | rfl <;> decide) ha (by omega))
  | _, _, _, _, .binary al lt b, .closure al' lt' ln hd .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd'⟩ := b.hdr
    exact absurd (some_eq_of hd hd')
      (hdr_fun_ne (by rcases hs with rfl | rfl <;> decide) (by rcases hs with rfl | rfl <;> decide) ha (by omega))
  | _, _, _, _, .closure al lt ln hd .., .subBinary al' lt' _ _ _ _ hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_fun_ne (by decide) (by decide) (by decide) (by omega))
  | _, _, _, _, .subBinary al lt _ _ _ _ hd' .., .closure al' lt' ln hd .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_fun_ne (by decide) (by decide) (by decide) (by omega))
  | _, _, _, _, .closure al lt .., .cons al' lt' .., e =>
    absurd e (bv_tag_ne al lt al' lt' (by decide) (by decide) (by decide))
  | _, _, _, _, .cons al lt .., .closure al' lt' .., e =>
    absurd e (bv_tag_ne al lt al' lt' (by decide) (by decide) (by decide))
  | _, _, _, _, .legacy r _, .closure al lt ln hd .., e => by
    obtain ⟨o, ro, -⟩ := r
    obtain ⟨st, ar, hs, ha, hd'⟩ := ro.boxed_hdr al lt (by rw [e, wordU_ptr al lt (by decide)])
    exact absurd (some_eq_of hd hd')
      (hdr_fun_ne (by rcases hs with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hs with rfl | rfl | rfl | rfl <;> decide) ha (by omega))
  | _, _, _, _, .closure al lt ln hd .., .legacy r _, e => by
    obtain ⟨o, ro, -⟩ := r
    obtain ⟨st, ar, hs, ha, hd'⟩ := ro.boxed_hdr al lt (by rw [← e, wordU_ptr al lt (by decide)])
    exact absurd (some_eq_of hd hd')
      (hdr_fun_ne (by rcases hs with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hs with rfl | rfl | rfl | rfl <;> decide) ha (by omega))

  | _, _, _, _, .closure al lt ln hd .., .flatMap al' lt' ln' kl vl hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_fun_ne (by decide) (by decide) (by omega) (by omega))
  | _, _, _, _, .flatMap al lt ln kl vl hd .., .closure al' lt' ln' hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd' hd) (hdr_fun_ne (by decide) (by decide) (by omega) (by omega))
  | _, _, _, _, .closure al lt ln hd .., .hamtMap al' lt' bm cl el hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_fun_ne (by decide) (by decide) (by omega) (by omega))
  | _, _, _, _, .hamtMap al lt bm cl el hd .., .closure al' lt' ln' hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd' hd) (hdr_fun_ne (by decide) (by decide) (by omega) (by omega))

  -- An export fun: its header is no other boxed header, its tag no cons tag.
  | _, _, _, _, .exportFun al lt _ ml hm fl hf ar ha, .exportFun al' lt' _ ml' hm' fl' hf' ar' ha', e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain rfl := encodeAtom_inj ml ml' (some_eq_of hm hm')
    obtain rfl := encodeAtom_inj fl fl' (some_eq_of hf hf')
    have := encodeSmall_inj (arity_fixnum ar) (arity_fixnum ar') (some_eq_of ha ha')
    obtain rfl : _ = _ := Int.ofNat.inj this
    rfl
  | _, _, _, _, .exportFun al lt hd .., .closure al' lt' ln' hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_export_ne (by decide) (by decide) (by omega))
  | _, _, _, _, .closure al lt ln hd .., .exportFun al' lt' hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd' hd) (hdr_export_ne (by decide) (by decide) (by omega))
  | _, _, _, _, .exportFun al lt hd .., .tuple al' lt' ln' hd' _, e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_export_ne (by decide) (by decide) (by omega))
  | _, _, _, _, .tuple al lt ln hd _, .exportFun al' lt' hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd' hd) (hdr_export_ne (by decide) (by decide) (by omega))
  | _, _, _, _, .exportFun al lt hd .., .binary al' lt' b, e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd'⟩ := b.hdr
    exact absurd (some_eq_of hd hd')
      (hdr_export_ne (by rcases hs with rfl | rfl <;> decide) (by rcases hs with rfl | rfl <;> decide) ha)
  | _, _, _, _, .binary al lt b, .exportFun al' lt' hd .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd'⟩ := b.hdr
    exact absurd (some_eq_of hd hd')
      (hdr_export_ne (by rcases hs with rfl | rfl <;> decide) (by rcases hs with rfl | rfl <;> decide) ha)
  | _, _, _, _, .exportFun al lt hd .., .subBinary al' lt' _ _ _ _ hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_export_ne (by decide) (by decide) (by decide))
  | _, _, _, _, .subBinary al lt _ _ _ _ hd' .., .exportFun al' lt' hd .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_export_ne (by decide) (by decide) (by decide))
  | _, _, _, _, .exportFun al lt .., .cons al' lt' .., e =>
    absurd e (bv_tag_ne al lt al' lt' (by decide) (by decide) (by decide))
  | _, _, _, _, .cons al lt .., .exportFun al' lt' .., e =>
    absurd e (bv_tag_ne al lt al' lt' (by decide) (by decide) (by decide))
  | _, _, _, _, .legacy r _, .exportFun al lt hd .., e => by
    obtain ⟨o, ro, -⟩ := r
    obtain ⟨st, ar, hs, ha, hd'⟩ := ro.boxed_hdr al lt (by rw [e, wordU_ptr al lt (by decide)])
    exact absurd (some_eq_of hd hd')
      (hdr_export_ne (by rcases hs with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hs with rfl | rfl | rfl | rfl <;> decide) ha)
  | _, _, _, _, .exportFun al lt hd .., .legacy r _, e => by
    obtain ⟨o, ro, -⟩ := r
    obtain ⟨st, ar, hs, ha, hd'⟩ := ro.boxed_hdr al lt (by rw [← e, wordU_ptr al lt (by decide)])
    exact absurd (some_eq_of hd hd')
      (hdr_export_ne (by rcases hs with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hs with rfl | rfl | rfl | rfl <;> decide) ha)

  -- A boxed pid, port or reference: its header is no other boxed header, its tag no cons tag.
  | _, _, _, _, .entity al lt r, .entity al' lt' r', e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact r.functional r'
  | _, _, _, _, .entity al lt r, .tuple al' lt' ln' hd' _, e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd⟩ := r.hdr
    exact absurd (some_eq_of hd hd') (hdr_sub_ne (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by decide) ha ln')
  | _, _, _, _, .tuple al lt ln hd _, .entity al' lt' r', e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd'⟩ := r'.hdr
    exact absurd (some_eq_of hd' hd) (hdr_sub_ne (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by decide) ha ln)
  | _, _, _, _, .entity al lt r, .closure al' lt' ln' hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd⟩ := r.hdr
    exact absurd (some_eq_of hd hd') (hdr_sub_ne (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by decide) ha (by omega))
  | _, _, _, _, .closure al lt ln hd .., .entity al' lt' r', e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd'⟩ := r'.hdr
    exact absurd (some_eq_of hd' hd) (hdr_sub_ne (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by decide) ha (by omega))
  | _, _, _, _, .entity al lt r, .exportFun al' lt' hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd⟩ := r.hdr
    exact absurd (some_eq_of hd hd') (hdr_sub_ne (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by decide) ha (by decide))
  | _, _, _, _, .exportFun al lt hd .., .entity al' lt' r', e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd'⟩ := r'.hdr
    exact absurd (some_eq_of hd' hd) (hdr_sub_ne (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by decide) ha (by decide))
  | _, _, _, _, .entity al lt r, .binary al' lt' b, e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd⟩ := r.hdr
    obtain ⟨st', ar', hs', ha', hd'⟩ := b.hdr
    exact absurd (some_eq_of hd hd')
      (hdr_sub_ne (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> rcases hs' with rfl | rfl <;> decide)
        (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hs' with rfl | rfl <;> decide) ha ha')
  | _, _, _, _, .binary al lt b, .entity al' lt' r', e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd⟩ := r'.hdr
    obtain ⟨st', ar', hs', ha', hd'⟩ := b.hdr
    exact absurd (some_eq_of hd hd')
      (hdr_sub_ne (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> rcases hs' with rfl | rfl <;> decide)
        (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hs' with rfl | rfl <;> decide) ha ha')
  | _, _, _, _, .entity al lt r, .subBinary al' lt' _ _ _ _ hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd⟩ := r.hdr
    exact absurd (some_eq_of hd hd') (hdr_sub_ne (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by decide) ha (by decide))
  | _, _, _, _, .subBinary al lt _ _ _ _ hd' .., .entity al' lt' r, e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd⟩ := r.hdr
    exact absurd (some_eq_of hd hd') (hdr_sub_ne (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by decide) ha (by decide))
  | _, _, _, _, .entity al lt .., .cons al' lt' .., e =>
    absurd e (bv_tag_ne al lt al' lt' (by decide) (by decide) (by decide))
  | _, _, _, _, .cons al lt .., .entity al' lt' .., e =>
    absurd e (bv_tag_ne al lt al' lt' (by decide) (by decide) (by decide))
  | _, _, _, _, .legacy r _, .entity al lt r', e => by
    obtain ⟨o, ro, -⟩ := r
    obtain ⟨st', ar', hs', ha', hd'⟩ := ro.boxed_hdr al lt (by rw [e, wordU_ptr al lt (by decide)])
    obtain ⟨st, ar, hs, ha, hd⟩ := r'.hdr
    exact absurd (some_eq_of hd hd')
      (hdr_sub_ne (by rcases hs with rfl | rfl | rfl | rfl | rfl <;>
          rcases hs' with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hs' with rfl | rfl | rfl | rfl <;> decide) ha ha')
  | _, _, _, _, .entity al lt r', .legacy r _, e => by
    obtain ⟨o, ro, -⟩ := r
    obtain ⟨st', ar', hs', ha', hd'⟩ := ro.boxed_hdr al lt (by rw [← e, wordU_ptr al lt (by decide)])
    obtain ⟨st, ar, hs, ha, hd⟩ := r'.hdr
    exact absurd (some_eq_of hd hd')
      (hdr_sub_ne (by rcases hs with rfl | rfl | rfl | rfl | rfl <;>
          rcases hs' with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hs' with rfl | rfl | rfl | rfl <;> decide) ha ha')

  -- A local port: an immediate with sub-tag `0x07`, no pointer and no legacy encoding.
  | _, _, _, _, .port (n := a) ha, .port (n := b) hb, e => by
    have := congrArg BitVec.toNat e
    rw [bv_port_toNat ha, bv_port_toNat hb] at this
    have : a = b := by omega
    subst this; rfl
  | _, _, _, _, .port hn, .legacy r _, e => by
    obtain ⟨o, ro, -⟩ := r
    exact absurd (by rw [← e, wordU_port hn]; exact wordClass_port hn) ro.wordClass_ne_port
  | _, _, _, _, .legacy r _, .port hn, e => by
    obtain ⟨o, ro, -⟩ := r
    exact absurd (by rw [e, wordU_port hn]; exact wordClass_port hn) ro.wordClass_ne_port
  | _, _, _, _, .port hn, .binary al' lt' _, e => absurd e (port_ne_ptr hn al' lt' (by decide))
  | _, _, _, _, .binary al' lt' _, .port hn, e => absurd e.symm (port_ne_ptr hn al' lt' (by decide))
  | _, _, _, _, .port hn, .subBinary al' lt' .., e => absurd e (port_ne_ptr hn al' lt' (by decide))
  | _, _, _, _, .subBinary al' lt' .., .port hn, e => absurd e.symm (port_ne_ptr hn al' lt' (by decide))
  | _, _, _, _, .port hn, .cons al' lt' .., e => absurd e (port_ne_ptr hn al' lt' (by decide))
  | _, _, _, _, .cons al' lt' .., .port hn, e => absurd e.symm (port_ne_ptr hn al' lt' (by decide))
  | _, _, _, _, .port hn, .tuple al' lt' .., e => absurd e (port_ne_ptr hn al' lt' (by decide))
  | _, _, _, _, .tuple al' lt' .., .port hn, e => absurd e.symm (port_ne_ptr hn al' lt' (by decide))
  | _, _, _, _, .port hn, .closure al' lt' .., e => absurd e (port_ne_ptr hn al' lt' (by decide))
  | _, _, _, _, .closure al' lt' .., .port hn, e => absurd e.symm (port_ne_ptr hn al' lt' (by decide))
  | _, _, _, _, .port hn, .exportFun al' lt' .., e => absurd e (port_ne_ptr hn al' lt' (by decide))
  | _, _, _, _, .exportFun al' lt' .., .port hn, e => absurd e.symm (port_ne_ptr hn al' lt' (by decide))
  | _, _, _, _, .port hn, .entity al' lt' .., e => absurd e (port_ne_ptr hn al' lt' (by decide))
  | _, _, _, _, .entity al' lt' .., .port hn, e => absurd e.symm (port_ne_ptr hn al' lt' (by decide))
  -- Export funs, entities and ports against maps.
  | _, _, _, _, .exportFun al lt hd .., .flatMap al' lt' ln kl vl hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd' hd) (hdr_map_ne (by decide) (by decide) (by omega) (by decide))
  | _, _, _, _, .flatMap al lt ln kl vl hd .., .exportFun al' lt' hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by decide) (by decide) (by omega) (by decide))
  | _, _, _, _, .exportFun al lt hd .., .hamtMap al' lt' bm cl el hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd' hd) (hdr_map_ne (by decide) (by decide) (by omega) (by decide))
  | _, _, _, _, .hamtMap al lt bm cl el hd .., .exportFun al' lt' hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by decide) (by decide) (by omega) (by decide))
  | _, _, _, _, .entity al lt r, .flatMap al' lt' ln kl vl hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd⟩ := r.hdr
    exact absurd (some_eq_of hd' hd) (hdr_map_ne (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by omega) ha)
  | _, _, _, _, .flatMap al lt ln kl vl hd .., .entity al' lt' r', e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd'⟩ := r'.hdr
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by omega) ha)
  | _, _, _, _, .entity al lt r, .hamtMap al' lt' bm cl el hd' .., e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd⟩ := r.hdr
    exact absurd (some_eq_of hd' hd) (hdr_map_ne (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by omega) ha)
  | _, _, _, _, .hamtMap al lt bm cl el hd .., .entity al' lt' r', e => by
    obtain rfl := bv_ptr_inj al lt al' lt' (by decide) e
    obtain ⟨st, ar, hs, ha, hd'⟩ := r'.hdr
    exact absurd (some_eq_of hd hd') (hdr_map_ne (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide) (by omega) ha)
  | _, _, _, _, .port hn, .flatMap al' lt' .., e => absurd e (port_ne_ptr hn al' lt' (by decide))
  | _, _, _, _, .flatMap al' lt' .., .port hn, e => absurd e.symm (port_ne_ptr hn al' lt' (by decide))
  | _, _, _, _, .port hn, .hamtMap al' lt' .., e => absurd e (port_ne_ptr hn al' lt' (by decide))
  | _, _, _, _, .hamtMap al' lt' .., .port hn, e => absurd e.symm (port_ne_ptr hn al' lt' (by decide))
  termination_by structural _ _ _ _ r _ _ => r

theorem FullReprElems.functional' {h : HeapView} :
    ∀ {a a' : Nat} {es es' : List FullVal}, FullReprElems h a es → FullReprElems h a' es' →
      a = a' → es.length = es'.length → es = es'
  | _, _, _, _, .nil, .nil, _, _ => rfl
  | _, _, _, _, .nil, .cons .., _, hl => by simp at hl
  | _, _, _, _, .cons .., .nil, _, hl => by simp at hl
  | _, _, _, _, .cons hw re rs, .cons hw' re' rs', ha, hl => by
    subst ha
    obtain rfl := some_eq_of hw hw'
    rw [FullRepr.functional' re re' rfl, FullReprElems.functional' rs rs' rfl (by simpa using hl)]
  termination_by structural _ _ _ _ r _ _ _ => r

theorem HamtKids.functional' {h : HeapView} :
    ∀ {path slots path' slots' : List Nat} {a c c' : Nat} {es es' : List (FullVal × FullVal)},
      HamtKids h path slots a c es → HamtKids h path' slots' a c' es' → c = c' → es = es'
  | _, _, _, _, _, _, _, _, _, .nil, .nil, _ => rfl
  | _, _, _, _, _, _, _, _, _, .nil, .leaf .., hc => by omega
  | _, _, _, _, _, _, _, _, _, .nil, .node .., hc => by omega
  | _, _, _, _, _, _, _, _, _, .leaf .., .nil, hc => by omega
  | _, _, _, _, _, _, _, _, _, .node .., .nil, hc => by omega
  | _, _, _, _, _, _, _, _, _, .leaf al lt hc hk hv rk rv _ rs, .leaf al' lt' hc' hk' hv' rk' rv' _ rs', hn => by
    have hq := uint64_ofNat_inj (by omega) (by omega) (some_eq_of hc hc')
    obtain rfl : _ = _ := Nat.add_right_cancel hq
    obtain rfl := some_eq_of hk hk'
    obtain rfl := some_eq_of hv hv'
    rw [FullRepr.functional' rk rk' rfl, FullRepr.functional' rv rv' rfl,
      HamtKids.functional' rs rs' (by omega)]
  | _, _, _, _, _, _, _, _, _, .node al lt hc n rs, .node al' lt' hc' n' rs', hn => by
    have hq := uint64_ofNat_inj (by omega) (by omega) (some_eq_of hc hc')
    obtain rfl : _ = _ := Nat.add_right_cancel hq
    rw [HamtNode.functional' n n', HamtKids.functional' rs rs' (by omega)]
  | _, _, _, _, _, _, _, _, _, .leaf al lt hc .., .node al' lt' hc' .., _ =>
    absurd (some_eq_of hc hc') (leaf_ne_node al lt al' lt')
  | _, _, _, _, _, _, _, _, _, .node al lt hc .., .leaf al' lt' hc' .., _ =>
    absurd (some_eq_of hc' hc) (leaf_ne_node al' lt' al lt)
  termination_by structural _ _ _ _ _ _ _ _ _ r _ _ => r

theorem HamtNode.functional' {h : HeapView} :
    ∀ {path path' : List Nat} {q : Nat} {es es' : List (FullVal × FullVal)},
      HamtNode h path q es → HamtNode h path' q es' → es = es'
  | _, _, _, _, _, .inner bm cl hd hm _ ks, .inner bm' cl' hd' hm' _ ks' => by
    have hn := (makeHeader_injective (by decide) (by decide) (by omega) (by omega) (some_eq_of hd hd')).2
    exact HamtKids.functional' ks ks' (by omega)
  | _, _, _, _, _, .collision nl el hd hm _ _ ps, .collision nl' el' hd' hm' _ _ ps' => by
    have hn := (makeHeader_injective (by decide) (by decide) (by omega) (by omega) (some_eq_of hd hd')).2
    exact HamtPairs.functional' ps ps' (by omega)
  | _, _, _, _, _, .inner bm cl hd hm .., .collision nl el hd' hm' .. => by
    have := small_word_inj (by omega) (by omega) (some_eq_of hm hm')
    omega
  | _, _, _, _, _, .collision nl el hd hm .., .inner bm cl hd' hm' .. => by
    have := small_word_inj (by omega) (by omega) (some_eq_of hm hm')
    omega
  termination_by structural _ _ _ _ _ r _ => r

theorem HamtPairs.functional' {h : HeapView} :
    ∀ {a : Nat} {es es' : List (FullVal × FullVal)}, HamtPairs h a es → HamtPairs h a es' →
      es.length = es'.length → es = es'
  | _, _, _, .nil, .nil, _ => rfl
  | _, _, _, .nil, .cons .., hl => by simp at hl
  | _, _, _, .cons .., .nil, hl => by simp at hl
  | _, _, _, .cons hk hv rk rv rs, .cons hk' hv' rk' rv' rs', hl => by
    obtain rfl := some_eq_of hk hk'
    obtain rfl := some_eq_of hv hv'
    rw [FullRepr.functional' rk rk' rfl, FullRepr.functional' rv rv' rfl,
      HamtPairs.functional' rs rs' (by simpa using hl)]
  termination_by structural _ _ _ r _ _ => r
end

/-- **Functionality.** A word represents at most one value in a given heap view. -/
theorem FullRepr.functional {h : HeapView} {w : BitVec 64} {v v' : FullVal}
    (r : FullRepr h w v) (r' : FullRepr h w v') : v = v' :=
  FullRepr.functional' r r' rfl

/-! ## The extension is conservative -/

mutual
/-- No bitstring, closure, reference, port, external pid or map anywhere in the value (inside its cons cells and
tuples included): the values with a legacy encoding (`RefinesVal` has no map constructor). -/
def binFree : FullVal → Bool
  | .bitstring _ => false
  | .fn _ _ => false
  | .ref _ => false
  | .port _ => false
  | .pid e => e.node == 0
  | .cons hd tl => binFree hd && binFree tl
  | .tuple es => binFreeL es
  | .map _ => false
  | _ => true

def binFreeL : List FullVal → Bool
  | [] => true
  | e :: es => binFree e && binFreeL es
end

mutual
/-- A representation of a bitstring-free value is a legacy encoding. -/
theorem FullRepr.toLegacy {h : HeapView} :
    ∀ {w : BitVec 64} {v : FullVal}, FullRepr h w v → binFree v = true →
      RefinesLegacyWord h.stable (wordU w) v
  | _, _, .legacy r _, _ => r
  | _, _, .binary .., hb => by simp [binFree] at hb
  | _, _, .subBinary .., hb => by simp [binFree] at hb
  | _, _, .closure .., hb => by simp [binFree] at hb
  | _, _, .flatMap .., hb => by simp [binFree] at hb
  | _, _, .hamtMap .., hb => by simp [binFree] at hb
  | _, _, .exportFun .., hb => by simp [binFree] at hb
  | _, _, .entity _ _ r, hb => by cases r <;> simp [binFree, extNode] at hb
  | _, _, .port .., hb => by simp [binFree] at hb
  | _, _, .cons al lt hh ht rh rt, hb => by
    simp only [binFree, Bool.and_eq_true] at hb
    obtain ⟨oh, roh, rfl⟩ := FullRepr.toLegacy rh hb.1
    obtain ⟨ot, rot, rfl⟩ := FullRepr.toLegacy rt hb.2
    rw [wordU_ofNat_toNat] at roh rot
    refine ⟨.cons oh ot, ?_, rfl⟩
    rw [wordU_ptr al lt (by decide)]
    exact .cons al lt hh ht roh rot
  | _, _, .tuple (es := es) al lt ln hd els, hb => by
    simp only [binFree] at hb
    obtain ⟨olds, rels, rfl⟩ := FullReprElems.toLegacy els hb
    have hl : (FullVal.ofVals olds).length = olds.length := ofVals_length' olds
    refine ⟨.tuple olds, ?_, rfl⟩
    rw [wordU_ptr al lt (by decide)]
    exact .tuple al lt (by rw [← hl]; exact ln) (by rw [← hl]; exact hd) rels

theorem FullReprElems.toLegacy {h : HeapView} :
    ∀ {a : Nat} {es : List FullVal}, FullReprElems h a es → binFreeL es = true →
      ∃ olds, RefinesElems h.stable a olds ∧ FullVal.ofVals olds = es
  | _, _, .nil, _ => ⟨[], .nil, rfl⟩
  | _, _, .cons hw re rs, hb => by
    simp only [binFreeL, Bool.and_eq_true] at hb
    obtain ⟨o, ro, rfl⟩ := FullRepr.toLegacy re hb.1
    obtain ⟨os, ros, rfl⟩ := FullReprElems.toLegacy rs hb.2
    rw [wordU_ofNat_toNat] at ro
    exact ⟨o :: os, .cons hw ro ros, rfl⟩
end

/-- **Conservativity.** On bitstring-free values the representation is the legacy encoding,
exactly as before cons cells and tuples could hold any representation: the old content of every
clause that reads `FullRepr` is unchanged. -/
theorem FullRepr.iff_legacy {h : HeapView} {w : BitVec 64} {v : FullVal} (hb : binFree v = true) :
    FullRepr h w v ↔ RefinesLegacyWord h.stable (wordU w) v :=
  ⟨fun r => r.toLegacy hb, FullRepr.of_legacy⟩

theorem wordU_theNonValue : wordU (BitVec.ofNat 64 0x13) = termTheNonValue := by decide

/-- `THE_NON_VALUE` represents no value. -/
theorem FullRepr.not_nonValue {h : HeapView} {v : FullVal} :
    ¬ FullRepr h (BitVec.ofNat 64 0x13) v := by
  suffices ∀ w, FullRepr h w v → w ≠ BitVec.ofNat 64 0x13 from fun r => this _ r rfl
  intro w r e
  cases r with
  | legacy r _ =>
    obtain ⟨o, ro, -⟩ := r
    exact ro.ne_theNonValue (by rw [e]; exact wordU_theNonValue)
  | binary al lt =>
    have := congrArg BitVec.toNat e
    rw [bv_ptr_toNat al lt (by decide)] at this
    simp at this; omega
  | subBinary al lt =>
    have := congrArg BitVec.toNat e
    rw [bv_ptr_toNat al lt (by decide)] at this
    simp at this; omega
  | cons al lt =>
    have := congrArg BitVec.toNat e
    rw [bv_ptr_toNat al lt (by decide)] at this
    simp at this; omega
  | tuple al lt =>
    have := congrArg BitVec.toNat e
    rw [bv_ptr_toNat al lt (by decide)] at this
    simp at this; omega
  | closure al lt =>
    have := congrArg BitVec.toNat e
    rw [bv_ptr_toNat al lt (by decide)] at this
    simp at this; omega
  | flatMap al lt =>
    have := congrArg BitVec.toNat e
    rw [bv_ptr_toNat al lt (by decide)] at this
    simp at this; omega
  | hamtMap al lt =>
    have := congrArg BitVec.toNat e
    rw [bv_ptr_toNat al lt (by decide)] at this
    simp at this; omega
  | exportFun al lt =>
    have := congrArg BitVec.toNat e
    rw [bv_ptr_toNat al lt (by decide)] at this
    simp at this; omega
  | entity al lt =>
    have := congrArg BitVec.toNat e
    rw [bv_ptr_toNat al lt (by decide)] at this
    simp at this; omega
  | port hn =>
    have := congrArg BitVec.toNat e
    rw [bv_port_toNat hn] at this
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
