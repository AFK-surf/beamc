import BeamcProofs.CertCheck.FactVal
import BeamcProofs.CertCheck.NameField
import BeamcProofs.Sim.FullReprAlloc

/-!
# A field of a term is a term (FIELD-VAL)

The object a term's word names holds the words of its fields, each representing a term (`FullRepr`). So the word at an
offset the base's tag and size facts allow, not a boxed object's header, represents one (`field_word`). The epoch's
memory has every word of the epoch's view, so a load of the epoch there reads that word (`isField_repr`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.FieldVal

open BeamcCore.CertCheck
open BeamcProofs.Spec (FullVal)
open BeamcProofs.Sim
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Rebuild (w_plain)
open BeamcProofs.CertCheck.HeapZoneOf
open BeamcProofs.CertCheck.FactDefs (ObjFacts)
open BeamcProofs.CertCheck.Region (TermWord)
open BeamcProofs.CertCheck.NameField (isField_cases)

/-- A list-tagged word represents a cons cell. -/
theorem cons_of_tag {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v) (t : w.toNat % 4 = 1) :
    ∃ hd tl, v = .cons hd tl := by
  have hp := (repr_tag r).1
  cases r with
  | legacy hl hc =>
    obtain ⟨o, -, rfl⟩ := hl
    exfalso
    cases o <;> simp [FullVal.ofVal, ptag, isCell] at hp hc <;> (try split at hp) <;> omega
  | cons al lt h1 h2 => exact ⟨_, _, rfl⟩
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

/-- **The field at an offset the facts allow holds a term's word.** `low`: the view's addresses are machine addresses. -/
theorem field_word {hv : HeapView} {st : certcheck_mach.MState} {b : U32} {k : I64} {w : BitVec 64} {v : FullVal}
    (low : ∀ a x, hv.stable a = some x → a < 2 ^ 64) (hr : FullRepr hv w v) (ho : ObjFacts st b v)
    (tw : TermWord b k 8#u8 st) (ne : k ≠ (-2)#i64) :
    ∃ x v', hv.stable (w + k.bv).toNat = some x ∧ FullRepr hv (BitVec.ofNat 64 x.toNat) v' := by
  obtain ⟨-, -, tag, ht, hbc⟩ := tw
  have tagOf : tag.val < 4 → w.toNat % 4 = tag.val := by
    intro lt
    rcases fact_of_entry ht with e | ⟨e, he, h1, h2⟩
    · rw [e, max_val] at lt; exact absurd lt (by decide)
    · rw [(repr_tag hr).1, ← h2]
      exact ho.1 e (by simpa [BeamcProofs.Ssa.deref_val] using he) h1
  have fin : ∀ a x v', hv.stable a = some x → FullRepr hv (BitVec.ofNat 64 x.toNat) v' →
      (w.toNat : Int) + k.val = a →
      ∃ x v', hv.stable (w + k.bv).toNat = some x ∧ FullRepr hv (BitVec.ofNat 64 x.toNat) v' := by
    intro a x v' hx hr' ha
    have lt := low a x hx
    have e : (w + k.bv).toNat = a := by
      have := BootRegion.toNat_add_int (x := w) (k := k) (by omega) (by omega)
      omega
    exact ⟨x, v', by rw [e]; exact hx, hr'⟩
  rcases hbc with hb | hl
  · obtain ⟨rfl, i, n, hk, hi, hn⟩ := boxedTest_word hb
    have i0 : i ≠ 0 := by
      rintro rfl
      refine ne (IScalar.eq_of_val_eq ?_)
      have : ((-2)#i64 : I64).val = -2 := by decide
      rw [this]
      omega
    rcases size_of_entry hn with rfl | ⟨e, he, h1, h2⟩
    · have : (1#i64 : I64).val = 1 := by decide
      omega
    · obtain ⟨es, rfl, hes⟩ := ho.2 e (by simpa [BeamcProofs.Ssa.deref_val] using he) h1
      obtain ⟨p, ws, -, -, hp, hlen, -, hws, rws⟩ := FullRepr.tuple_fields hr
      rw [h2] at hes
      have li : i - 1 < ws.length := by omega
      have hx := WordsAt.get (i - 1) li hws
      exact fin _ _ _ hx ((List.forall₂_iff_get.mp rws).2 (i - 1) li (by omega)) (by omega)
  · unfold Region.consTest at hl
    split at hl
    · rename_i htag
      subst htag
      obtain ⟨hd, tl, rfl⟩ := cons_of_tag hr ((tagOf (by rw [tag_list]; omega)).trans tag_list)
      obtain ⟨p, hw, tw, -, -, hp, ⟨h1, h2, -⟩, r1, r2⟩ := FullRepr.cons_cells hr
      split at hl
      · rename_i hk; subst hk
        have : ((-1)#i64 : I64).val = -1 := by decide
        exact fin _ _ _ h1 r1 (by omega)
      · have hk : k = 7#i64 := of_decide_eq_true (Result.ok_injective hl)
        subst hk
        have : (7#i64 : I64).val = 7 := by decide
        exact fin _ _ _ h2 r2 (by omega)
    · cases Result.ok_injective hl

/-- `base_off`'s address shapes hold of a path's valuation. -/
theorem addrVal {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv} {ρ : Nat → BitVec 64}
    (pv : PathVal (wArena ar) E ρ) : MemReadSem.AddrVal (fun i : U32 => ρ i.val) ar := by
  have im : ∀ (k : U32) (c : U64), ar.nodes.val[k.val]? = some (.Imm c) → ρ k.val = c.bv := by
    intro k c hk
    have hw : (wArena ar)[k.val]? = some (.Imm c) := by
      simpa [ofExtracted] using w_plain hk (by simp [decodeLeaf])
    rw [pv.imm _ _ hw]
    exact (BitVec.ofNat_toNat 64 c.bv).trans (BitVec.setWidth_eq _)
  refine ⟨fun i b k c hi hk => ?_, fun i b k c hi hk => ?_⟩
  · have hw : (wArena ar)[i.val]? = some (.Add b k) := by
      simpa [ofExtracted] using w_plain hi (by simp [decodeLeaf])
    show ρ i.val = ρ b.val + c.bv
    rw [← im k c hk]
    exact pv.add _ _ _ hw
  · have hw : (wArena ar)[i.val]? = some (.Sub b k) := by
      simpa [ofExtracted] using w_plain hi (by simp [decodeLeaf])
    show ρ i.val = ρ b.val - c.bv
    rw [← im k c hk]
    exact pv.sub _ _ _ hw

/-- **A field of a term represents a term** in the epoch's view, where the epoch's memory holds the view (`vw`).
`held`: each term of the state represents a value of which the state's facts are true. -/
theorem isField_repr {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {x : U32}
    (h : certcheck_mach.is_field ar st x = ok true) {E : WEnv} {ρ : Nat → BitVec 64} {m : Memory}
    (pv : PathVal (wArena ar) E ρ) (hm : E.memAt st.epoch.val = some m)
    (vw : ∀ a y, E.view.stable a = some y → Memory.words m a = some y)
    (held : ∀ b ∈ st.terms.val, ∃ v, FullRepr E.view (ρ b.val) v ∧ ObjFacts st b v) :
    ∃ v, FullRepr E.view (ρ x.val) v := by
  obtain ⟨a, b, k, hn, hbo, ne, tw⟩ := isField_cases h
  obtain ⟨v, hr, ho⟩ := held b (by simpa [BeamcProofs.Ssa.deref_val] using Region.contains_mem tw.1)
  have low : ∀ a y, E.view.stable a = some y → a < 2 ^ 64 := fun a y hy => by
    have h1 := vw a y hy
    unfold Memory.words at h1
    split at h1
    · rename_i al; exact al.2
    · cases h1
  obtain ⟨y, v', hy, hr'⟩ := field_word low hr ho tw ne
  have hw := vw _ _ hy
  unfold Memory.words at hw
  split at hw
  swap
  · cases hw
  have wl : (wArena ar)[x.val]? = some (.Load a st.epoch) := by
    simpa [ofExtracted] using w_plain hn (by simp [decodeLeaf])
  have el : ρ x.val = m.read64 (ρ a.val) := pv.load _ _ _ m wl hm
  have ea : ρ a.val = ρ b.val + k.bv := MemReadSem.base_off_sound (addrVal pv) hbo
  have ey : y.toNat = (m.read64 (ρ a.val)).toNat := by
    rw [← Option.some.inj hw, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (BitVec.isLt _), BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ea]
  refine ⟨v', ?_⟩
  rw [el, ← BitVec.setWidth_eq (m.read64 (ρ a.val)), ← BitVec.ofNat_toNat, ← ey]
  exact hr'

end BeamcProofs.CertCheck.FieldVal
