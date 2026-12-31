import BeamcProofs.CertCheck.SegprodGcSite
import BeamcProofs.CertCheck.BootRegion
import BeamcProofs.CertCheck.FactDefs

/-!
# HEAP-ZONE: the words of a moved object lie in the new heap (V2)

A term word (`Region.TermWord`) is a word of a cons cell, the header word of a boxed object, or, with a size
fact, a word of a tuple. Which of these a node's word is follows from the value it represents, and a collection
keeps values: the primary tag of a representation is determined by the value (`ptag_det`), and every
representation of a cons / tuple / boxed value has the words in question in its view (`repr_cons`,
`repr_tuple`, `repr_tag`). `heapZone_of` puts them together: the value-level tag and size facts and the nodes'
new representations give `HeapZone`; `heapZone_of_out` and `heapZone_of_boundary` state it at a `Gc` step and at a
collecting barrier.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.HeapZoneOf

open BeamcCore.CertCheck
open BeamcProofs.Spec
open BeamcProofs.Sim
open BeamcProofs.CertCheck.Region (Zones TermWord)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.CertCheck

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

/-! ## The checker's facts -/

theorem tag_boxed : abi.TAG_PRIMARY_BOXED.val = 2 := by unfold abi.TAG_PRIMARY_BOXED; rfl
theorem tag_list : abi.TAG_PRIMARY_LIST.val = 1 := by unfold abi.TAG_PRIMARY_LIST; rfl
theorem max_val : (core.num.U64.MAX).val = 2 ^ 64 - 1 := by
  first | rfl | (unfold core.num.U64.MAX; rfl) | scalar_tac

theorem fact_of_entry {xs : Slice (U32 × U64)} {x : U32} {t : U64}
    (h : certcheck_mach.fact_of xs x = ok t) :
    t = core.num.U64.MAX ∨ ∃ e ∈ xs.val, e.1 = x ∧ e.2 = t := by
  unfold certcheck_mach.fact_of certcheck_mach.fact_of_loop at h
  refine loop_success _ (fun y => y.2 = core.num.U64.MAX ∨ ∃ e ∈ xs.val, e.1 = x ∧ e.2 = y.2)
    (fun y => y = core.num.U64.MAX ∨ ∃ e ∈ xs.val, e.1 = x ∧ e.2 = y) ?_ ?_ _ _ (.inl rfl) h
  · rintro ⟨i, o⟩ y' inv step
    unfold certcheck_mach.fact_of_loop.body at step
    dsimp only at step
    split at step
    · split at step
      · obtain ⟨⟨i2, i3⟩, hx, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨o1, ho, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i4, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at e
        subst e
        obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
        have ho' : (if i2 = x then ok i3 else ok o) = ok o1 := ho
        by_cases hi : i2 = x
        · rw [ite_eq_left hi] at ho'
          cases Result.ok_injective ho'
          exact .inr ⟨(i2, i3), by rw [he]; exact List.getElem_mem hlt, hi, rfl⟩
        · rw [ite_eq_right hi] at ho'
          cases Result.ok_injective ho'
          exact inv
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨i, o⟩ y inv step
    unfold certcheck_mach.fact_of_loop.body at step
    dsimp only at step
    split at step
    · split at step
      · obtain ⟨⟨i2, i3⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨o1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i4, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e; exact inv
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e; exact inv

/-- `size_of_obj` answers 1 (the header word) or a size fact's. -/
theorem size_of_entry {xs : Slice (U32 × I64)} {x : U32} {n : I64}
    (h : certcheck_mach.size_of_obj xs x = ok n) :
    n = 1#i64 ∨ ∃ e ∈ xs.val, e.1 = x ∧ e.2 = n := by
  unfold certcheck_mach.size_of_obj certcheck_mach.size_of_obj_loop at h
  refine loop_success _ (fun y => y.2 = 1#i64 ∨ ∃ e ∈ xs.val, e.1 = x ∧ e.2 = y.2)
    (fun y => y = 1#i64 ∨ ∃ e ∈ xs.val, e.1 = x ∧ e.2 = y) ?_ ?_ _ _ (.inl rfl) h
  · rintro ⟨i, o⟩ y' inv step
    unfold certcheck_mach.size_of_obj_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨⟨i2, i3⟩, hx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i4, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at e
      subst e
      obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
      have ho' : (if i2 = x then (if i3 > o then ok i3 else ok o) else ok o) = ok o1 := ho
      by_cases hi : i2 = x
      · rw [ite_eq_left hi] at ho'
        split at ho'
        · cases Result.ok_injective ho'
          exact .inr ⟨(i2, i3), by rw [he]; exact List.getElem_mem hlt, hi, rfl⟩
        · cases Result.ok_injective ho'
          exact inv
      · rw [ite_eq_right hi] at ho'
        cases Result.ok_injective ho'
        exact inv
    · cases Result.ok_injective step
  · rintro ⟨i, o⟩ y inv step
    unfold certcheck_mach.size_of_obj_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨⟨i2, i3⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i4, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e; exact inv

/-- The word a boxed test accepts: word `i` of the object, below its size. -/
theorem boxedTest_word {tag : U64} {k : I64} {b : U32} {st : certcheck_mach.MState}
    (h : Region.boxedTest tag k b st = ok true) :
    tag = abi.TAG_PRIMARY_BOXED ∧ ∃ (i : Nat) (n : I64), k.val = 8 * (i : Int) - 2 ∧ (i : Int) < n.val ∧
      certcheck_mach.size_of_obj (alloc.vec.Vec.deref st.sizes) b = ok n := by
  unfold Region.boxedTest at h
  split at h
  · rename_i ht
    split at h
    · rename_i hk
      obtain ⟨i1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i2, h2, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i h0
        obtain ⟨i3, h3, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
        have hlt : i3.val < n.val := of_decide_eq_true (Result.ok_injective h)
        have hk' : -2 ≤ k.val := by
          have : ((-2)#i64 : I64).val ≤ k.val := hk
          have e : ((-2)#i64 : I64).val = -2 := by decide
          omega
        have e1 : i1.val = k.val + 2 := (SegprodSound.i64_add h1).1
        have h8 : (8#i64 : I64).val = 8 := by decide
        have e2 : i2.val = i1.val % 8 := by
          have sp := IScalar.rem_spec i1 (y := 8#i64) (by decide)
          rw [h2, WP.spec_ok] at sp
          rw [sp, h8, Int.tmod_eq_emod_of_nonneg (by omega)]
        have e3 : i3.val = i1.val / 8 := by
          obtain ⟨z, hz, hv⟩ := IScalar.div_spec (x := i1) (y := 8#i64) (by decide)
            (fun hc => by rw [h8] at hc; exact absurd hc.2 (by decide))
          have ez := Result.ok_injective (h3.symm.trans hz); subst ez
          rw [hv, h8, Int.tdiv_eq_ediv_of_nonneg (by omega)]
        have e0 : i2.val = 0 := by rw [h0]; rfl
        exact ⟨ht, i3.val.toNat, n, by omega, by omega, hn⟩
      · cases Result.ok_injective h
    · cases Result.ok_injective h
  · cases Result.ok_injective h

/-- **A term word lies in the zone of the view's words**: `b`'s word `w` represents a value of which `b`'s tag and size
facts are true, so the word at the offset the facts allow is a word of its object. -/
theorem termWord_region {hv' : HeapView} {Z : Nat → Nat → Prop} {st' : Coh.MState} {b : U32} {k : I64} {wd : U8}
    {w : BitVec 64} {v : FullVal} (zone : ∀ a x, hv'.stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Z a 8)
    (hr : FullRepr hv' w v) (ho : FactDefs.ObjFacts st' b v) (tw : TermWord b k wd st') :
    (w + k.bv).toNat + wd.val ≤ 2 ^ 64 ∧ Z (w + k.bv).toNat wd.val := by
  obtain ⟨-, rfl, tag, ht, hbc⟩ := tw
  -- the tag fact's value is the word's tag
  have tagOf : tag.val < 4 → w.toNat % 4 = tag.val := by
    intro lt
    rcases fact_of_entry ht with e | ⟨e, he, h1, h2⟩
    · rw [e, max_val] at lt; exact absurd lt (by decide)
    · rw [(repr_tag hr).1, ← h2]
      exact ho.1 e (by simpa [BeamcProofs.Ssa.deref_val] using he) h1
  -- a word of the view, at the offset
  have fin : ∀ a x, hv'.stable a = some x → (w.toNat : Int) + k.val = a →
      (w + k.bv).toNat + (8#u8 : U8).val ≤ 2 ^ 64 ∧
      Z (w + k.bv).toNat (8#u8 : U8).val := by
    intro a x hx ha
    obtain ⟨le, hz⟩ := zone a x hx
    have e : (w + k.bv).toNat = a := by
      have := BootRegion.toNat_add_int (x := w) (k := k) (by omega) (by omega)
      omega
    rw [e]
    exact ⟨le, hz⟩
  rcases hbc with hb | hl
  · obtain ⟨rfl, i, n, hk, hi, hn⟩ := boxedTest_word hb
    have t2 : w.toNat % 4 = 2 := (tagOf (by rw [tag_boxed]; omega)).trans tag_boxed
    rcases size_of_entry hn with rfl | ⟨e, he, h1, h2⟩
    · have : (1#i64 : I64).val = 1 := by decide
      obtain ⟨x, hx⟩ := (repr_tag hr).2 t2
      exact fin _ x hx (by omega)
    · obtain ⟨es, rfl, hes⟩ := ho.2 e (by simpa [BeamcProofs.Ssa.deref_val] using he) h1
      obtain ⟨p, -, -, hp, words⟩ := repr_tuple hr
      rw [h2] at hes
      obtain ⟨x, hx⟩ := words i (by omega)
      exact fin _ x hx (by omega)
  · unfold Region.consTest at hl
    split at hl
    · rename_i htag
      subst htag
      obtain ⟨p, -, -, hp, ⟨x, hx⟩, ⟨y, hy⟩⟩ := repr_cons hr ((tagOf (by rw [tag_list]; omega)).trans tag_list)
      split at hl
      · rename_i hk; subst hk
        have : ((-1)#i64 : I64).val = -1 := by decide
        exact fin _ x hx (by omega)
      · have hk : k = 7#i64 := of_decide_eq_true (Result.ok_injective hl)
        subst hk
        have : (7#i64 : I64).val = 7 := by decide
        exact fin _ y hy (by omega)
    · cases Result.ok_injective hl

/-- **HEAP-ZONE** from the value-level facts. `zone`: every word the new view reads lies in the new heap zone;
`held`: a term of the collected state that the base names is a `Term` value node whose moved word represents its
value in the new view (its old word was a root's); `tagV` / `sizeV` (LV): the tag and size facts are true of the
values, at value nodes (a fact's node may be another one). -/
theorem heapZone_of {Zn' : Zones} {ar1 : Coh.Arena} {st1 st' : Coh.MState} {E : SsaSym.W.WEnv}
    {ρ : Nat → BitVec 64} {g : BitVec 64 → BitVec 64} {hv' : HeapView}
    (zone : ∀ a x, hv'.stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn'.heap a 8)
    (held : ∀ b ∈ st'.terms.val, Live.StateNode st1 b.val →
      ((RouteB.Checker.MachInv.wArena ar1)[b.val]?.any SsaSym.W.isValueNode) = true →
      ∃ v, E.valNode b.val = some (.Term, v) ∧ FullRepr hv' (g (ρ b.val)) v)
    (tagV : ∀ e ∈ st'.tags.val, ((RouteB.Checker.MachInv.wArena ar1)[e.1.val]?.any SsaSym.W.isValueNode) = true →
      ∀ v, E.valNode e.1.val = some (.Term, v) → ptag v = e.2.val)
    (sizeV : ∀ e ∈ st'.sizes.val, ((RouteB.Checker.MachInv.wArena ar1)[e.1.val]?.any SsaSym.W.isValueNode) = true →
      ∀ v, E.valNode e.1.val = some (.Term, v) → ∃ es, v = .tuple es ∧ e.2.val ≤ es.length + 1) :
    SegprodGcSite.HeapZone Zn' ar1 st1 st' E ρ g := by
  intro b k w _ tw sn hvb
  have hbT : b ∈ st'.terms.val := by
    simpa [BeamcProofs.Ssa.deref_val] using Region.contains_mem tw.1
  obtain ⟨v, hvn, hr⟩ := held b hbT sn hvb
  have hw : GcMachProd.relocW (RouteB.Checker.MachInv.wArena ar1) E g ρ b.val = g (ρ b.val) := ite_eq_left ⟨hvb, v, hvn⟩
  rw [hw]
  exact termWord_region zone hr ⟨fun e he h1 => tagV e he (by rw [h1]; exact hvb) v (by rw [h1]; exact hvn),
    fun e he h1 => sizeV e he (by rw [h1]; exact hvb) v (by rw [h1]; exact hvn)⟩ tw

/-- **The new view reads the new heap zone**: every word of `heapView` lies in `zonesOf`'s heap zone when the zone's
top is at or above the heap register. -/
theorem zone_heapView {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {s : MachEv.State W}
    (sep : MachEv.Separated arch abi s) (osep : MachEv.OffSeparated abi prog s) {top : Nat}
    (htop : s.proc.youngLo.toNat ≤ top) (htop2 : top ≤ (MachEv.ctxWord abi s .heapLimit).toNat)
    (hh : (s.m.regs arch.heapReg).toNat ≤ top) :
    ∀ a x, (MachEv.heapView arch prog s).stable a = some x →
      a + 8 ≤ 2 ^ 64 ∧ (ZonesOf.zonesOf arch abi prog s sep osep top htop htop2).heap a 8 := by
  intro a x h
  have hlt := (s.m.regs arch.heapReg).isLt
  simp only [MachEv.heapView] at h
  by_cases hca : (List.range 8).any (fun i => s.proc.ctxAddrs (a + i)) = true
  · simp [hca] at h
  · have hcaf : (List.range 8).any (fun i => s.proc.ctxAddrs (a + i)) = false :=
      Bool.eq_false_iff.mpr hca
    have hnc : ∀ y, a ≤ y → y < a + 8 → s.proc.ctxAddrs y = false := by
      intro y h1 h2
      have := List.any_eq_false.mp hcaf (y - a) (by rw [List.mem_range]; omega)
      simpa [show a + (y - a) = y by omega] using this
    simp only [hcaf, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hr
      exact ⟨by omega, by omega, .inl ⟨hr.1, by omega, hnc⟩⟩
    · have hs : ((s.proc.off a).orElse fun _ => prog.literals a).isSome := by rw [h]; rfl
      exact ⟨(osep a hs).1, by omega, .inr ⟨a, hs, le_rfl, le_rfl⟩⟩

/-! ## The collected state's terms were held by roots -/

section Held
open BeamcProofs.CertCheck.Coh BeamcProofs.CertCheck.Live BeamcProofs.CertCheck.ApplyGcSpec
open BeamcProofs.CertCheck.WalkGcStep BeamcProofs.CertCheck.GcMachProd BeamcProofs.CertCheck.EvalStable
open BeamcProofs.RouteB.Checker.MachInv BeamcProofs.SsaSym.W

/-- Root registers and carried slots that hold a value node hold a `Term` one (`termRoots`). -/
def TermLane (ar2 : Coh.Arena) (roots : Slice opt_verify.seg.Loc) (regs : List (U32 × U32))
    (carry : List (U32 × U8 × U32)) (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)) : Prop :=
  (∀ e ∈ regs, certcheck_mach.loc_in roots (.Reg e.1) = ok true →
    ((wArena ar2)[e.2.val]?.any isValueNode) = true → ∀ t v, vn e.2.val = some (t, v) → t = .Term) ∧
  (∀ e ∈ carry, ((wArena ar2)[e.2.2.val]?.any isValueNode) = true →
    ∀ t v, vn e.2.2.val = some (t, v) → t = .Term)

/-- What a node's word was before the collection: a `Term` value a root held. -/
def WasHeld (R : Reads) (ar1 : Coh.Arena) (roots : Slice opt_verify.seg.Loc) (E : WEnv) (ρ : Nat → BitVec 64)
    (b : Nat) : Prop :=
  ∃ v, E.valNode b = some (.Term, v) ∧ FullRepr E.view (ρ b) v ∧ HeldW R (wArena ar1) E ρ roots (ρ b)

/-- **A term a collection kept** is a `Term` value node of the base whose old word represents its value and was a
root's (`RootHeld`). On the clauses `GcOut` and `BoundaryOut` share. -/
private theorem fresh_of_moved {ar1 ar2 : Coh.Arena} {st1 : Coh.MState}
    {v : alloc.vec.Vec (U32 × U32)} {roots saved : Slice opt_verify.seg.Loc} {en : Bool}
    {Mv : alloc.vec.Vec (U32 × U32 × U32)} {Pa : alloc.vec.Vec certcheck_mach.Past}
    {Q : U32 × U32 × U32 → Prop}
    (recd : Recorded st1 v.val roots Mv Pa Q)
    (hMv1 : ∀ m ∈ st1.moved.val, m.1.val ≤ st1.epoch.val)
    (hreg : ∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      ApplyGc.RegOK ar1 ar2 st1.epoch.val st1 en roots saved st1.regs.val[j] v.val[j])
    (hQ : ∀ m, Q m → ((wArena ar1)[m.2.2.val]?.any isValueNode) = false)
    (no2 : ar2.overflow = false) {ep' w k : U32}
    (hep' : ep'.val = st1.epoch.val + 1) (hm : (ep', w, k) ∈ Mv.val) :
    ((wArena ar1)[k.val]?.any isValueNode) = false := by
  obtain ⟨-, nw, hnw, hall⟩ := recd
  have hmnw : (ep', w, k) ∈ nw := by
    rw [hnw] at hm
    rcases List.mem_append.mp hm with hm0 | hmnw
    · have := hMv1 _ hm0; dsimp only at this; omega
    · exact hmnw
  rcases hall _ hmnw with ⟨-, hne, j, hj, hj', hstj, hvj, -⟩ | hq
  · have hge : ar1.nodes.val.length ≤ k.val := by
      rcases hreg j hj hj' with ⟨-, ⟨heq, -⟩ | hf⟩
      · exfalso; exact hne (by rw [← hstj, ← hvj, heq])
      · have hl := (hf no2).1
        dsimp only at hvj; rw [← hvj]; exact hl
    have hnone : (wArena ar1)[k.val]? = none := by
      rw [List.getElem?_eq_none]; simp [wArena]; exact hge
    simp [hnone]
  · exact hQ _ hq

theorem termHeld_core {Zn : Zones} {R : Reads} {roots saved : Slice opt_verify.seg.Loc} {en : Bool}
    {ar1 ar2 : Coh.Arena} {st1 : Coh.MState} {v : alloc.vec.Vec (U32 × U32)}
    {carry : alloc.vec.Vec (U32 × U8 × U32)} {T : alloc.vec.Vec U32}
    (hcar : ∀ e ∈ carry.val, CarryOK R ar1 st1 en roots e ar2) (g12 : ApplyGc.FreshGrow ar1 ar2)
    (hlen : v.val.length = st1.regs.val.length)
    (hreg : ∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      ApplyGc.RegOK ar1 ar2 st1.epoch.val st1 en roots saved st1.regs.val[j] v.val[j])
    (hT : ∀ e ∈ T.val, ((wArena ar1)[e.val]?.any isValueNode) = true →
      e ∈ st1.terms.val ∧ ApplyGc.RootHeld ar2 roots v.val carry.val e)
    (s8 : Slots8 roots)
    (slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
      MachTree (wArena ar1) ad.val ∧ isFlagsLeaf ((wArena ar1)[ad.val]?) = false)
    (no2 : ar2.overflow = false) (sm2 : ar2.nodes.val.length ≤ 4294967295)
    (wf2 : BeamcProofs.SsaSym.W.Arena.WF (wArena ar2))
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar1 st1 E ρ φ)
    (cv : BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1)
    (lane : TermLane ar2 roots v.val carry.val E.valNode) :
    ∀ b ∈ T.val, ((wArena ar1)[b.val]?.any isValueNode) = true →
      WasHeld R ar1 roots E ρ b.val ∨
        (en = false ∧ ∃ val, E.valNode b.val = some (.Term, val) ∧ FullRepr E.view (ρ b.val) val) := by
  intro b hb hvb1
  obtain ⟨hb1, ⟨u, hu⟩, hh⟩ := hT b hb hvb1
  have pre : ar1.nodes.val <+: ar2.nodes.val := g12.1
  have no1 := no_back g12.2.1 no2
  have hlt : b.val < ar1.nodes.val.length := by
    by_contra hge
    have hu' := hu
    rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?] at hu'
    cases hn : ar2.nodes.val[b.val]? with
    | none => rw [hn] at hu'; cases hu'
    | some nd =>
      obtain ⟨f, rfl⟩ := g12.2.2 no2 b.val (by omega) nd hn
      rw [hn] at hu'
      cases hu'
  have hv2 : ((wArena ar2)[b.val]?.any isValueNode) = true := by rw [hu]; rfl
  have hv1 : ((wArena ar1)[b.val]?.any isValueNode) = true := by
    rw [← wArena_getElem?_of_lt pre hlt]; exact hv2
  have hl : E.live b.val :=
    cv b.val (.inl (.inr (.inr (.inr (.inr ⟨b, hb1, rfl⟩))))) ar2 ⟨pre, g12.2.1⟩ no2 sm2 wf2 b.val .refl hv2
  obtain ⟨t, val, hvn, hlr⟩ := hc.pv.value _ hl hv1
  rcases hh with ⟨e, he, rfl, hr⟩ | ⟨e, he, rfl⟩
  · have ht := lane.1 e he hr hv2 t val hvn
    subst ht
    obtain ⟨e0, he0, h1, ⟨h2, -⟩ | hf⟩ := regOK_of_mem hlen hreg he
    · exact .inl ⟨val, hvn, hlr, .inl ⟨e.1, hr, by rw [h1, h2]; exact hc.hm.regs _ _ ⟨e0, he0, rfl, rfl⟩⟩⟩
    · have := (hf no2).1
      omega
  · have ht := lane.2 e he hv2 t val hvn
    subst ht
    rcases hcar e he with ⟨-, hm8, -, ad, hm, ⟨-, hgood⟩, -⟩ | ⟨-, -, ⟨r, -, -, hn⟩, -⟩ | ⟨hen, -⟩ | ⟨-, -, -, -, hfr⟩
    · have hg := hgood (slotTree ad _ hm).1 E ρ φ hc
      unfold Coh.GoodV at hg
      rw [(slotTree ad _ hm).2] at hg
      have hg' : ρ e.1.val = evalC (wArena ar1) E ρ R ad.val := hg
      exact .inl ⟨val, hvn, hlr, .inr (.inl ⟨ad, _, hm, by rw [← hg']; exact hm8 (carry8 s8 (hcar e he)) E ρ φ hc⟩)⟩
    · rw [hn no1] at hv1; simp [isValueNode] at hv1
    · exact .inr ⟨hen, val, hvn, hlr⟩
    · exfalso
      obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp (show (wArena ar1)[e.2.2.val]?.isSome by
        rw [← Option.ne_none_iff_isSome]; intro h; rw [h] at hv1; simp at hv1)
      have := (List.getElem?_eq_some_iff.mp hw').1
      simp only [wArena, List.length_map] at this
      have := (hfr no2).1; omega

/-- **`HeapZone` from held terms**: what the collector did to the roots (`gImm`, `gReg`, `gSlot`: `GcSite.move`'s and
`BarSite.move`'s clauses), the zone of the new view, and LV's tag and size facts. -/
theorem heapZone_of_held {Zn' : Zones} {R R' : Reads} {roots : Slice opt_verify.seg.Loc} {ar1 : Coh.Arena}
    {st1 st' : Coh.MState} {E : WEnv} {ρ : Nat → BitVec 64}
    (was : ∀ b ∈ st'.terms.val, StateNode st1 b.val → ((wArena ar1)[b.val]?.any isValueNode) = true →
      WasHeld R ar1 roots E ρ b.val)
    {g : BitVec 64 → BitVec 64} {hv' : HeapView} (gImm : ∀ w, w &&& 3#64 = 3#64 → g w = w)
    (gReg : ∀ r : U32, certcheck_mach.loc_in roots (.Reg r) = ok true →
      ∀ v, FullRepr E.view (R.reg r.val) v →
        R'.reg r.val = g (R.reg r.val) ∧ FullRepr hv' (R'.reg r.val) v)
    (gSlot : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
      ∀ v, FullRepr E.view (R.mem.read64 (evalC (wArena ar1) E ρ R ad.val)) v →
        R'.mem.read64 (evalC (wArena ar1) E ρ R ad.val) = g (R.mem.read64 (evalC (wArena ar1) E ρ R ad.val)) ∧
        FullRepr hv' (R'.mem.read64 (evalC (wArena ar1) E ρ R ad.val)) v)
    (zone : ∀ a x, hv'.stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn'.heap a 8)
    (tagV : ∀ e ∈ st'.tags.val, ((wArena ar1)[e.1.val]?.any isValueNode) = true →
      ∀ v, E.valNode e.1.val = some (.Term, v) → ptag v = e.2.val)
    (sizeV : ∀ e ∈ st'.sizes.val, ((wArena ar1)[e.1.val]?.any isValueNode) = true →
      ∀ v, E.valNode e.1.val = some (.Term, v) → ∃ es, v = .tuple es ∧ e.2.val ≤ es.length + 1) :
    SegprodGcSite.HeapZone Zn' ar1 st1 st' E ρ g := by
  refine heapZone_of zone (fun b hb sn hval => ?_) tagV sizeV
  obtain ⟨v, hvn, hr, hh⟩ := was b hb sn hval
  refine ⟨v, hvn, ?_⟩
  rcases hh with ⟨r, hr0, hw⟩ | ⟨ad, wd, hm, hw⟩ | himm
  · obtain ⟨e1, e2⟩ := gReg r hr0 v (hw ▸ hr)
    rw [← hw, ← e1]; exact e2
  · obtain ⟨e1, e2⟩ := gSlot ad wd hm v (hw ▸ hr)
    rw [← hw, ← e1]; exact e2
  · rw [gImm _ himm]; exact SegprodGcSite.FullRepr.imm himm hr

/-- **`HeapZone` at a `Gc` step**, the facts at the base `(ar1, st1)` (the collected ones are among them). -/
theorem heapZone_of_out {Zn Zn' : Zones} {R R' : Reads} {lits : certcheck_word.Lits} {ar : Coh.Arena}
    {st : Coh.MState} {roots kept saved : Slice opt_verify.seg.Loc} {room : U32} {en : Bool}
    {ar1 ar2 arF : Coh.Arena} {st1 st2 stF : Coh.MState}
    (out : GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF)
    (s8 : Slots8 roots)
    (slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
      MachTree (wArena ar1) ad.val ∧ isFlagsLeaf ((wArena ar1)[ad.val]?) = false)
    (no2 : ar2.overflow = false) (sm2 : ar2.nodes.val.length ≤ 4294967295)
    (wf2 : BeamcProofs.SsaSym.W.Arena.WF (wArena ar2))
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar1 st1 E ρ φ)
    (cv : BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1)
    (lane : TermLane ar2 roots st2.regs.val st2.mem.val E.valNode)
    {g : BitVec 64 → BitVec 64} {hv' : HeapView} (gImm : ∀ w, w &&& 3#64 = 3#64 → g w = w)
    (gKeep : en = false → (∀ w, g w = w) ∧ ∀ w v, FullRepr E.view w v → FullRepr hv' w v)
    (gReg : ∀ r : U32, certcheck_mach.loc_in roots (.Reg r) = ok true →
      ∀ v, FullRepr E.view (R.reg r.val) v →
        R'.reg r.val = g (R.reg r.val) ∧ FullRepr hv' (R'.reg r.val) v)
    (gSlot : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
      ∀ v, FullRepr E.view (R.mem.read64 (evalC (wArena ar1) E ρ R ad.val)) v →
        R'.mem.read64 (evalC (wArena ar1) E ρ R ad.val) = g (R.mem.read64 (evalC (wArena ar1) E ρ R ad.val)) ∧
        FullRepr hv' (R'.mem.read64 (evalC (wArena ar1) E ρ R ad.val)) v)
    (zone : ∀ a x, hv'.stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn'.heap a 8)
    (tagV : ∀ e ∈ st1.tags.val, ((wArena ar1)[e.1.val]?.any isValueNode) = true →
      ∀ v, E.valNode e.1.val = some (.Term, v) → ptag v = e.2.val)
    (sizeV : ∀ e ∈ st1.sizes.val, ((wArena ar1)[e.1.val]?.any isValueNode) = true →
      ∀ v, E.valNode e.1.val = some (.Term, v) → ∃ es, v = .tuple es ∧ e.2.val ≤ es.length + 1)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    SegprodGcSite.HeapZone Zn' ar1 st1 st2 E ρ g := by
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, rfl, ⟨-, recd⟩, ch, hep1, -, hcar, g12, hlen, hreg, hG, hT, hZ, -, -, -, -⟩ := out
  have hMv1 : ∀ m ∈ st1.moved.val, m.1.val ≤ st1.epoch.val := by
    intro m hm; rw [ch.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm; rw [hep1]; exact hMv m hm
  have hQ : ∀ m, SlotNameOf R ar1 st1 roots carry.val m ar2 →
      ((wArena ar1)[m.2.2.val]?.any isValueNode) = false := by
    intro m hm
    have hge : ar1.nodes.val.length ≤ m.2.2.val := hm.2.2.2.1 no2
    have hnone : (wArena ar1)[m.2.2.val]? = none := by
      rw [List.getElem?_eq_none]; simp [wArena]; exact hge
    simp [hnone]
  refine heapZone_of zone (fun b hb _ hvb => ?_)
    (fun e he hve => by
      rcases hG e he with ⟨he1, -⟩ | ⟨ep', w, sz, hep', hm, -, -⟩
      · exact tagV e he1 hve
      · rw [fresh_of_moved recd hMv1 hreg hQ no2 hep' hm] at hve; cases hve)
    (fun e he hve => by
      rcases hZ e he with ⟨he1, -⟩ | ⟨ep', w, tag, hep', hm, -, -⟩
      · exact sizeV e he1 hve
      · rw [fresh_of_moved recd hMv1 hreg hQ no2 hep' hm] at hve; cases hve)
  rcases termHeld_core hcar g12 hlen hreg
      (fun e he hve => by
        rcases hT e he with h | ⟨ep', w, tag, sz, hep', hm, -⟩
        · exact h
        · rw [fresh_of_moved recd hMv1 hreg hQ no2 hep' hm] at hve; cases hve)
      s8 slotTree no2 sm2 wf2 hc cv lane b hb hvb with
    ⟨val, hvn, hr, hh⟩ | ⟨hen, val, hvn, hr⟩
  · refine ⟨val, hvn, ?_⟩
    rcases hh with ⟨r, hr0, hw⟩ | ⟨ad, wd, hm, hw⟩ | himm
    · obtain ⟨e1, e2⟩ := gReg r hr0 val (hw ▸ hr)
      rw [← hw, ← e1]; exact e2
    · obtain ⟨e1, e2⟩ := gSlot ad wd hm val (hw ▸ hr)
      rw [← hw, ← e1]; exact e2
    · rw [gImm _ himm]; exact SegprodGcSite.FullRepr.imm himm hr
  · obtain ⟨gid, gr⟩ := gKeep hen
    exact ⟨val, hvn, by rw [gid]; exact gr _ _ hr⟩

/-- **`HeapZone` at a collecting barrier** (for `BarZone.zone_of_heapZone`): `(arB, stB)` the boundary's base, `stA`
its result, `st'` the state after the barrier. `newT`: a term `st'` names is one the boundary kept, or, on a value
node, one the base does not name (a result: BAR-RES-NEW, `BarResNew.resNew_val`); `subT` / `subZ`: the barrier adds no tag or size fact. -/
theorem heapZone_of_boundary {Zn Zn' : Zones} {R R' : Reads} {lits : certcheck_word.Lits} {ar : Coh.Arena}
    {st : Coh.MState} {roots saved : Slice opt_verify.seg.Loc} {c : alloc.vec.Vec (U32 × U8 × U32)}
    {ar1 ar2 : Coh.Arena} {st1 stA st' : Coh.MState}
    (out : BoundaryOut R lits ar st roots saved true c true ar1 st1 ar2 stA)
    (newT : ∀ b ∈ st'.terms.val, b ∈ stA.terms.val ∨
      (((wArena ar1)[b.val]?.any isValueNode) = true → ¬ StateNode st1 b.val))
    (subT : ∀ e ∈ st'.tags.val, e ∈ stA.tags.val) (subZ : ∀ e ∈ st'.sizes.val, e ∈ stA.sizes.val)
    (s8 : Slots8 roots)
    (slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
      MachTree (wArena ar1) ad.val ∧ isFlagsLeaf ((wArena ar1)[ad.val]?) = false)
    (no2 : ar2.overflow = false) (sm2 : ar2.nodes.val.length ≤ 4294967295)
    (wf2 : BeamcProofs.SsaSym.W.Arena.WF (wArena ar2))
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar1 st1 E ρ φ)
    (cv : BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1)
    (lane : TermLane ar2 roots stA.regs.val c.val E.valNode)
    {g : BitVec 64 → BitVec 64} {hv' : HeapView} (gImm : ∀ w, w &&& 3#64 = 3#64 → g w = w)
    (gReg : ∀ r : U32, certcheck_mach.loc_in roots (.Reg r) = ok true →
      ∀ v, FullRepr E.view (R.reg r.val) v →
        R'.reg r.val = g (R.reg r.val) ∧ FullRepr hv' (R'.reg r.val) v)
    (gSlot : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
      ∀ v, FullRepr E.view (R.mem.read64 (evalC (wArena ar1) E ρ R ad.val)) v →
        R'.mem.read64 (evalC (wArena ar1) E ρ R ad.val) = g (R.mem.read64 (evalC (wArena ar1) E ρ R ad.val)) ∧
        FullRepr hv' (R'.mem.read64 (evalC (wArena ar1) E ρ R ad.val)) v)
    (zone : ∀ a x, hv'.stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn'.heap a 8)
    (tagV : ∀ e ∈ st1.tags.val, ((wArena ar1)[e.1.val]?.any isValueNode) = true →
      ∀ v, E.valNode e.1.val = some (.Term, v) → ptag v = e.2.val)
    (sizeV : ∀ e ∈ st1.sizes.val, ((wArena ar1)[e.1.val]?.any isValueNode) = true →
      ∀ v, E.valNode e.1.val = some (.Term, v) → ∃ es, v = .tuple es ∧ e.2.val ≤ es.length + 1)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    SegprodGcSite.HeapZone Zn' ar1 st1 st' E ρ g := by
  obtain ⟨v, T, G, Z, Mv, Pa, C, rfl, ⟨-, recd⟩, ch, hep1, -, hcar, g12, hlen, hreg, hG, hT, hZ, -⟩ := out
  have hMv1 : ∀ m ∈ st1.moved.val, m.1.val ≤ st1.epoch.val := by
    intro m hm; rw [ch.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm; rw [hep1]; exact hMv m hm
  have hQ : ∀ m, (true = true ∧ SlotNameOf R ar1 st1 roots c.val m ar2) →
      ((wArena ar1)[m.2.2.val]?.any isValueNode) = false := by
    intro m hm
    have hge : ar1.nodes.val.length ≤ m.2.2.val := hm.2.2.2.2.1 no2
    have hnone : (wArena ar1)[m.2.2.val]? = none := by
      rw [List.getElem?_eq_none]; simp [wArena]; exact hge
    simp [hnone]
  exact heapZone_of_held
    (fun b hb sn hval => (termHeld_core (hcar rfl) g12 hlen hreg
      (fun e he hve => by
        rcases hT e he with h | ⟨ep', w, tag, sz, hep', hm, -⟩
        · exact h
        · rw [fresh_of_moved recd hMv1 hreg hQ no2 hep' hm] at hve; cases hve)
      s8 slotTree no2 sm2 wf2 hc cv lane b
      ((newT b hb).resolve_right (fun h => h hval sn)) hval).resolve_right (fun h => by cases h.1))
    gImm gReg gSlot zone
    (fun e he hve => by
      rcases hG e (subT e he) with ⟨he1, -⟩ | ⟨ep', w, sz, hep', hm, -, -⟩
      · exact tagV e he1 hve
      · rw [fresh_of_moved recd hMv1 hreg hQ no2 hep' hm] at hve; cases hve)
    (fun e he hve => by
      rcases hZ e (subZ e he) with ⟨he1, -⟩ | ⟨ep', w, tag, hep', hm, -, -⟩
      · exact sizeV e he1 hve
      · rw [fresh_of_moved recd hMv1 hreg hQ no2 hep' hm] at hve; cases hve)

end Held

/-! ## At the site lemmas (`SegprodGcSite`) -/

section Site
open BeamcProofs.CertCheck.Coh BeamcProofs.CertCheck.Live BeamcProofs.CertCheck.ApplyGcSpec
open BeamcProofs.CertCheck.WalkGcStep BeamcProofs.CertCheck.GcMachProd BeamcProofs.CertCheck.EvalStable
open BeamcProofs.RouteB.Checker.MachInv BeamcProofs.SsaSym.W
open BeamcProofs.Sim.MachEv BeamcProofs.CertCheck.SegprodGcSite BeamcProofs.CertCheck.SegprodSound
open BeamcProofs.CertCheck.SegprodGcInline
variable {W : Type}

/-- **The `heapZone` premise of `gcSite_collect_at`** (and, with `R = Reads.ofState s.m` and `l` the root itself, of
`gcSite_collect_mem` / `gcSite_collect`). `zone` is `zone_heapView` at `Zn' := zonesOf s'`. -/
theorem heapZone_collect {abi : Abi} {P : Prog} {runtime : BeamcProofs.Spec.Runtime W}
    {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId →
      List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop} {row : AbiRow}
    {s s' : State W} {tr : BeamcProofs.Spec.Trace} (sat : RowSat Arch.x86 abi P runtime signals row s tr s')
    (hc : row.collects = true) (hres : row.resumes = .next) (hws : row.writtenSlots s.m = [])
    (xg : row.TouchesBuf abi s.m → XExtraSep abi P s) {R R' : Reads}
    {ar : Coh.Arena} {st stF : Coh.MState} {kept saved roots : Slice opt_verify.seg.Loc} {room : U32} {en : Bool}
    {Zn Zn' : Zones} {ar1 ar2 arF : Coh.Arena} {st1 st2 : Coh.MState} {lits : certcheck_word.Lits}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {PE : WEnv → Prop}
    (out : GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF) (s8 : Slots8 roots)
    (slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
      MachTree (wArena ar1) ad.val ∧ isFlagsLeaf ((wArena ar1)[ad.val]?) = false)
    (no2 : ar2.overflow = false) (sm2 : ar2.nodes.val.length ≤ 4294967295)
    (wf2 : BeamcProofs.SsaSym.W.Arena.WF (wArena ar2)) (lane : TermLane ar2 roots st2.regs.val st2.mem.val vn)
    (regAt : ∀ r : U32, certcheck_mach.loc_in roots (.Reg r) = ok true →
      ∃ l ∈ machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites,
        R.reg r.val = s.read l ∧ R'.reg r.val = s'.read l)
    (slotAt : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → PE E → ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
      ∃ l ∈ machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites,
        R.mem.read64 (evalC (wArena ar1) E ρ R ad.val) = s.read l ∧
        R'.mem.read64 (evalC (wArena ar1) E ρ R ad.val) = s'.read l)
    (zone : ∀ a x, (heapView Arch.x86 P s').stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn'.heap a 8)
    (tagV : ∀ e ∈ st1.tags.val, ((wArena ar1)[e.1.val]?.any isValueNode) = true →
      ∀ v, vn e.1.val = some (.Term, v) → ptag v = e.2.val)
    (sizeV : ∀ e ∈ st1.sizes.val, ((wArena ar1)[e.1.val]?.any isValueNode) = true →
      ∀ v, vn e.1.val = some (.Term, v) → ∃ es, v = .tuple es ∧ e.2.val ≤ es.length + 1)
    (hEn : en = true)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → PE E → E.valNode = vn →
      BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → E.view.Le (heapView Arch.x86 P s) →
      ∀ g : BitVec 64 → BitVec 64, (∀ w, w &&& 3#64 = 3#64 → g w = w) →
      (∀ l ∈ machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites,
        (s.read l &&& 3#64 = 3#64 ∨ ∃ v, FullRepr (heapView Arch.x86 P s) (s.read l) v) →
          s'.read l = g (s.read l)) →
      SegprodGcSite.HeapZone Zn' ar1 st1 st2 E ρ g := by
  obtain ⟨-, -, -, -, -, hcol⟩ := rowSat_frame sat hres hws xg
  simp only [hc, ↓reduceIte] at hcol
  have hrep := hcol.1.1
  intro E ρ φ coh hP evn cv le g gImm gRoots
  subst evn
  refine heapZone_of_out (R' := R') (hv' := heapView Arch.x86 P s') out s8 slotTree no2 sm2 wf2 coh cv lane gImm
    (fun hf => Bool.noConfusion (hEn.symm.trans hf))
    (fun r hr v hv => ?_) (fun ad w hm v hv => ?_) zone tagV sizeV hMv
  · obtain ⟨l, hm, e, e'⟩ := regAt r hr
    rw [e] at hv
    have h := FullRepr.mono le hv
    rw [e, e']; exact ⟨gRoots _ hm (.inr ⟨v, h⟩), hrep _ hm v h⟩
  · obtain ⟨l, hm', e, e'⟩ := slotAt E ρ φ coh hP ad w hm
    rw [e] at hv
    have h := FullRepr.mono le hv
    rw [e, e']; exact ⟨gRoots _ hm' (.inr ⟨v, h⟩), hrep _ hm' v h⟩

/-- **The `heapZone` premise of `gcSite_keep`** (`GrowStack`, `g = id`). -/
theorem heapZone_keep {arch : Arch} {abi : Abi} {P : Prog} {runtime : BeamcProofs.Spec.Runtime W}
    {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId →
      List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop} {row : AbiRow}
    {s s' : State W} {tr : BeamcProofs.Spec.Trace} (sat : RowSat arch abi P runtime signals row s tr s')
    (hc : row.collects = false) (hres : row.resumes = .next) (hws : row.writtenSlots s.m = [])
    (xg : row.TouchesBuf abi s.m → XExtraSep abi P s) {p : mach_verify.segprod.Prod}
    {ar : Coh.Arena} {st stF : Coh.MState} {kept saved roots : Slice opt_verify.seg.Loc} {room : U32} {en : Bool}
    {Zn Zn' : Zones} {ar1 ar2 arF : Coh.Arena} {st1 st2 : Coh.MState} {lits : certcheck_word.Lits}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {PE : WEnv → Prop}
    (hroots : roots.val = argLocs p) (hargs : ∀ r ∈ p.ri.args.val, r.val ∈ row.regsKept)
    (out : GcOut (Reads.ofState s.m) lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF)
    (no2 : ar2.overflow = false) (sm2 : ar2.nodes.val.length ≤ 4294967295)
    (wf2 : BeamcProofs.SsaSym.W.Arena.WF (wArena ar2)) (lane : TermLane ar2 roots st2.regs.val st2.mem.val vn)
    (zone : ∀ a x, (heapView arch P s').stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn'.heap a 8)
    (tagV : ∀ e ∈ st1.tags.val, ((wArena ar1)[e.1.val]?.any isValueNode) = true →
      ∀ v, vn e.1.val = some (.Term, v) → ptag v = e.2.val)
    (sizeV : ∀ e ∈ st1.sizes.val, ((wArena ar1)[e.1.val]?.any isValueNode) = true →
      ∀ v, vn e.1.val = some (.Term, v) → ∃ es, v = .tuple es ∧ e.2.val ≤ es.length + 1)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    ∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ → PE E → E.valNode = vn →
      BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → E.view.Le (heapView arch P s) →
      SegprodGcSite.HeapZone Zn' ar1 st1 st2 E ρ id := by
  obtain ⟨-, -, hkr, -, -, hcol⟩ := rowSat_frame sat hres hws xg
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hcol
  have rk : ReprKept arch P s s' := hcol.2.2.1
  have keep := argLocs_kept hroots hargs hkr
  intro E ρ φ coh _ evn cv le
  subst evn
  refine heapZone_of_out (R' := Reads.ofState s'.m) (hv' := heapView arch P s') out
    (fun ad w hm => (argLocs_no_mem hroots hm).elim) (fun ad w hm => (argLocs_no_mem hroots hm).elim)
    no2 sm2 wf2 coh cv lane (fun _ _ => rfl) (fun _ => ⟨fun _ => rfl, fun w v hv => rk.1 w v (FullRepr.mono le hv)⟩)
    (fun r hr v hv => ?_)
    (fun ad w hm => (argLocs_no_mem hroots hm).elim) zone tagV sizeV hMv
  have e : s'.m.regs r.val = s.m.regs r.val := keep r hr
  refine ⟨e, ?_⟩
  show FullRepr _ (s'.m.regs r.val) v
  rw [e]; exact rk.1 _ _ (FullRepr.mono le hv)

end Site

end BeamcProofs.CertCheck.HeapZoneOf
