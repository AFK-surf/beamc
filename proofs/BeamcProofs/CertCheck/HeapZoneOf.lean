import BeamcProofs.CertCheck.SegprodGcSite

/-!
# HEAP-ZONE: the words of a moved object lie in the new heap (V2)

A term word (`Region.TermWord`) is a word of a cons cell, the header word of a boxed object, or, with a size
fact, a word of a tuple. Which of these a node's word is follows from the value it represents, and a collection
keeps values: the primary tag of a representation is determined by the value (`ptag_det`), and every
representation of a cons / tuple / boxed value has the words in question in its view (`repr_cons`,
`repr_tuple`, `repr_tag`). To do: `heapZone_of`, from the value-level tag and size facts
and the nodes' new representations.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.HeapZoneOf

open BeamcCore.CertCheck
open BeamcProofs.Spec
open BeamcProofs.Sim
open BeamcProofs.CertCheck.Region (Zones TermWord)

/-- The primary tag every representation of a value has. -/
noncomputable def ptag : FullVal → Nat
  | .int n => open Classical in if IsFixnum n then 3 else 2
  | .cons _ _ => 1
  | .atom _ => 3
  | .nil => 3
  | .pid i => if i.node = 0 then 3 else 2
  | .port i => if i.node = 0 then 3 else 2
  | _ => 2

theorem ofNat_mod {p k : Nat} (al : p % 8 = 0) (lt : p < 2 ^ 64) (hk : k < 4) :
    (BitVec.ofNat 64 (p + k)).toNat % 4 = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show p + k < 2 ^ 64 by omega)]; omega

theorem ofNat_sub {p k : Nat} (al : p % 8 = 0) (lt : p < 2 ^ 64) (hk : k < 4) :
    (BitVec.ofNat 64 (p + k)).toNat = p + k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show p + k < 2 ^ 64 by omega)]

/-- The legacy words: the tag, and the header word of a boxed one. -/
theorem refines_tag {m : Mem} {u : UInt64} {o : Val} (h : RefinesVal m u o) :
    u.toNat % 4 = ptag (FullVal.ofVal o) ∧
      (u.toNat % 4 = 2 → ∃ x, m (u.toNat - 2) = some x) := by
  cases h with
  | @small n hn =>
    have := encodeSmall_toNat_mod n
    refine ⟨?_, fun h => by omega⟩
    simp only [FullVal.ofVal, ptag, ite_eq_left hn]; omega
  | @atom id hid =>
    have := encodeAtom_toNat id hid
    exact ⟨by simp only [FullVal.ofVal, ptag]; omega, fun h => by omega⟩
  | nil => exact ⟨by simp only [FullVal.ofVal, ptag]; decide, fun h => absurd h (by decide)⟩
  | @pid n hn =>
    have := encodePid_toNat n hn
    exact ⟨by simp only [FullVal.ofVal, ptag, ite_true]; omega, fun h => by omega⟩
  | @cons p _ _ _ _ al lt =>
    have e : (UInt64.ofNat (p + 1)).toNat = p + 1 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [e]
    exact ⟨by simp only [FullVal.ofVal, ptag]; omega, fun h => by omega⟩
  | @tuple p _ al lt _ hh =>
    have e : (UInt64.ofNat (p + 2)).toNat = p + 2 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [e]
    exact ⟨by simp only [FullVal.ofVal, ptag]; omega, fun _ => ⟨_, hh⟩⟩
  | @float p _ al lt hh =>
    have e : (UInt64.ofNat (p + 2)).toNat = p + 2 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [e]
    exact ⟨by simp only [FullVal.ofVal, ptag]; omega, fun _ => ⟨_, hh⟩⟩
  | @bignum p n _ al lt hn _ hh =>
    have e : (UInt64.ofNat (p + 2)).toNat = p + 2 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [e]
    exact ⟨by simp only [FullVal.ofVal, ptag, ite_eq_right hn]; omega, fun _ => ⟨_, hh⟩⟩

theorem binRoot_header {h : HeapView} {p : Nat} {s : BitSlice} (b : BinRoot h p s) :
    ∃ x, h.stable p = some x := by
  cases b with
  | heap _ _ hh => exact ⟨_, hh⟩
  | refc _ _ hh => exact ⟨_, hh⟩

theorem entity_tag {h : HeapView} {p : Nat} {v : FullVal} (e : EntityAt h p v) :
    ptag v = 2 ∧ ∃ x, h.stable p = some x := by
  cases e with
  | ref2 hh => exact ⟨rfl, _, hh⟩
  | ref4 hh => exact ⟨rfl, _, hh⟩
  | resource hh => exact ⟨rfl, _, hh⟩
  | extRef _ _ hh => exact ⟨rfl, _, hh⟩
  | extPid hh => exact ⟨by simp [ptag, extNode], _, hh⟩
  | extPort hh => exact ⟨by simp [ptag, extNode], _, hh⟩

/-- **The value determines the primary tag**, and a boxed word's header is a word of the view. -/
theorem repr_tag {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v) :
    w.toNat % 4 = ptag v ∧ (w.toNat % 4 = 2 → ∃ x, h.stable (w.toNat - 2) = some x) := by
  have box : ∀ {p : Nat}, p % 8 = 0 → p < 2 ^ 64 → ptag v = 2 → (∃ x, h.stable p = some x) →
      w = BitVec.ofNat 64 (p + 2) →
      w.toNat % 4 = ptag v ∧ (w.toNat % 4 = 2 → ∃ x, h.stable (w.toNat - 2) = some x) := by
    rintro p al lt ht hx rfl
    refine ⟨by rw [ofNat_mod al lt (by omega), ht], fun _ => ?_⟩
    rw [ofNat_sub al lt (by omega)]; exact hx
  cases r with
  | legacy hl _ =>
    obtain ⟨o, rv, rfl⟩ := hl
    have e : (wordU w).toNat = w.toNat := by
      simp only [wordU, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt w.isLt
    have := refines_tag rv
    rwa [e] at this
  | binary al lt b => exact box al lt rfl (binRoot_header b) rfl
  | subBinary al lt _ _ _ _ hh => exact box al lt rfl ⟨_, hh⟩ rfl
  | cons al lt =>
    have := ofNat_mod al lt (k := 1) (by omega)
    exact ⟨this, fun h => by omega⟩
  | tuple al lt _ hh => exact box al lt rfl ⟨_, hh⟩ rfl
  | closure al lt _ hh => exact box al lt rfl ⟨_, hh⟩ rfl
  | exportFun al lt hh => exact box al lt rfl ⟨_, hh⟩ rfl
  | entity al lt e => exact box al lt (entity_tag e).1 (entity_tag e).2 rfl
  | @port n hn =>
    have : (BitVec.ofNat 64 (n * 64 + 7)).toNat = n * 64 + 7 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [this]
    exact ⟨by simp only [ptag, ite_true]; omega, fun h => by omega⟩
  | flatMap al lt _ _ _ hh => exact box al lt rfl ⟨_, hh⟩ rfl
  | hamtMap al lt _ _ _ hh => exact box al lt rfl ⟨_, hh⟩ rfl

/-- Two representations of one value have one primary tag. -/
theorem ptag_det {h h' : HeapView} {w w' : BitVec 64} {v : FullVal} (r : FullRepr h w v)
    (r' : FullRepr h' w' v) : w.toNat % 4 = w'.toNat % 4 :=
  (repr_tag r).1.trans (repr_tag r').1.symm

/-- A list-tagged word is a cons cell's address plus 1, both of whose words are in the view. -/
theorem repr_cons {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v)
    (t : w.toNat % 4 = 1) :
    ∃ p, p % 8 = 0 ∧ p < 2 ^ 64 ∧ w.toNat = p + 1 ∧ (∃ x, h.stable p = some x) ∧
      ∃ x, h.stable (p + 8) = some x := by
  have hp := (repr_tag r).1
  cases r with
  | legacy hl hc =>
    obtain ⟨o, -, rfl⟩ := hl
    exfalso
    cases o <;> simp [FullVal.ofVal, ptag, isCell] at hp hc <;> (try split at hp) <;> omega
  | cons al lt h1 h2 => exact ⟨_, al, lt, ofNat_sub al lt (by omega), ⟨_, h1⟩, ⟨_, h2⟩⟩
  | entity al lt e => rw [ofNat_mod al lt (by omega)] at t; omega
  | @port n hn =>
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at t; omega
  | binary al lt => rw [ofNat_mod al lt (by omega)] at t; omega
  | subBinary al lt => rw [ofNat_mod al lt (by omega)] at t; omega
  | tuple al lt => rw [ofNat_mod al lt (by omega)] at t; omega
  | closure al lt => rw [ofNat_mod al lt (by omega)] at t; omega
  | exportFun al lt => rw [ofNat_mod al lt (by omega)] at t; omega
  | flatMap al lt => rw [ofNat_mod al lt (by omega)] at t; omega
  | hamtMap al lt => rw [ofNat_mod al lt (by omega)] at t; omega

theorem elems_words {h : HeapView} : ∀ {es : List FullVal} {a : Nat}, FullReprElems h a es →
    ∀ i, i < es.length → ∃ x, h.stable (a + 8 * i) = some x
  | _ :: _, a, .cons hw _ rest, i, hi => by
    cases i with
    | zero => exact ⟨_, hw⟩
    | succ i =>
      obtain ⟨x, hx⟩ := elems_words rest i (by simpa using hi)
      exact ⟨x, by rw [show a + 8 * (i + 1) = a + 8 + 8 * i by omega]; exact hx⟩

/-- A tuple's header and element words are in the view. -/
theorem repr_tuple {h : HeapView} {w : BitVec 64} {es : List FullVal} (r : FullRepr h w (.tuple es)) :
    ∃ p, p % 8 = 0 ∧ p < 2 ^ 64 ∧ w.toNat = p + 2 ∧
      ∀ i, i ≤ es.length → ∃ x, h.stable (p + 8 * i) = some x := by
  cases r with
  | legacy hl hc => simp [isCell] at hc
  | entity al lt e => cases e
  | @tuple p _ al lt _ hh he =>
    refine ⟨p, al, lt, ofNat_sub al lt (by omega), fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨_, hh⟩
    | succ i =>
      obtain ⟨x, hx⟩ := elems_words he i (by omega)
      exact ⟨x, by rw [show p + 8 * (i + 1) = p + 8 + 8 * i by omega]; exact hx⟩

end BeamcProofs.CertCheck.HeapZoneOf
