/-
Interference check, part 2: locations, the occupancy invariant, `add_live`, `occupy_all`, `collides`, `check_params`.
-/
import BeamcProofs.Opt.Interf.Base

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.InterfProofs
open BeamcCore.Opt

/-! ## Locations and the occupancy invariant -/

/-- Location of value `x` (`none` = unassigned or out of range). -/
def locOf (loc : List Std.U32) (x : Nat) : Option Nat :=
  if h : x < loc.length then (if loc[x].val = U32.max then none else some loc[x].val) else none

/-- `occ[l]` names the live value at location `l`, and every live located value is recorded. -/
def Inv (loc occ : List Std.U32) (live : opt.util.BitSet) : Prop :=
  (∀ l (h : l < occ.length), occ[l].val ≠ U32.max → bmem live occ[l].val = true ∧ locOf loc occ[l].val = some l) ∧
  (∀ x l, bmem live x = true → locOf loc x = some l → ∃ h : l < occ.length, occ[l].val = x)

/-- Live located values have pairwise distinct locations. -/
theorem Inv.inj {loc occ live} (h : Inv loc occ live) (x y l : Nat) (hx : bmem live x = true) (hy : bmem live y = true)
    (hlx : locOf loc x = some l) (hly : locOf loc y = some l) : x = y := by
  obtain ⟨h1, e1⟩ := h.2 x l hx hlx
  obtain ⟨h2, e2⟩ := h.2 y l hy hly
  rw [← e1, ← e2]

theorem locOf_lt {loc x l} (h : locOf loc x = some l) : x < loc.length ∧ l = (loc[x]'(by
    unfold locOf at h; split at h <;> simp_all)).val ∧ l ≠ U32.max := by
  unfold locOf at h
  split at h
  · rename_i hx; split at h
    · simp at h
    · simp at h; refine ⟨hx, h.symm, ?_⟩; rw [← h]; assumption
  · simp at h

theorem locOf_some {loc : List Std.U32} {x : Nat} (hx : x < loc.length) (hn : loc[x].val ≠ U32.max) :
    locOf loc x = some loc[x].val := by
  simp [locOf, hx, hn]

theorem locOf_none {loc : List Std.U32} {x : Nat} (h : ¬ (x < loc.length ∧ ∃ hx : x < loc.length, loc[x].val ≠ U32.max)) :
    locOf loc x = none := by
  unfold locOf; split
  · rename_i hx; split
    · rfl
    · exact absurd ⟨hx, hx, by assumption⟩ h
  · rfl


theorem sidx {α} (v : Slice α) (i : Std.Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i = ok v.val[i.val] := by
  obtain ⟨x, hx, rfl⟩ := (spec_iff_ok _ _).1 (Slice.index_usize_spec v i h)
  exact hx

/-- One step of `add_live` on a value `x`: insert it; if it is new and located, claim its
location (failing if another value holds it). -/
theorem add_one_inv (loc occ : List Std.U32) (live live1 : opt.util.BitSet) (x : Nat) (occ' : List Std.U32)
    (hll : loc.length ≤ U32.max)
    (hlive1 : ∀ j, bmem live1 j = (bmem live j || decide (j = x)))
    (hinv : Inv loc occ live)
    (hocc : (bmem live x = true ∧ occ' = occ) ∨ (bmem live x = false ∧ locOf loc x = none ∧ occ' = occ) ∨
      (bmem live x = false ∧ ∃ l, ∃ hl : l < occ.length, locOf loc x = some l ∧
        (occ[l].val = U32.max ∨ occ[l].val = x) ∧ ∃ xv : Std.U32, xv.val = x ∧ occ' = occ.set l xv)) :
    Inv loc occ' live1 := by
  obtain ⟨I1, I2⟩ := hinv
  rcases hocc with ⟨hx, rfl⟩ | ⟨hx, hn, rfl⟩ | ⟨hx, l, hl, hlx, ho, xv, hxv, rfl⟩
  · refine ⟨fun l h hne => ?_, fun y l hy hly => ?_⟩
    · obtain ⟨a, b⟩ := I1 l h hne; exact ⟨by rw [hlive1, a]; simp, b⟩
    · rw [hlive1] at hy
      by_cases e : y = x
      · subst e; exact I2 y l hx hly
      · simp [e] at hy; exact I2 y l hy hly
  · refine ⟨fun l h hne => ?_, fun y l hy hly => ?_⟩
    · obtain ⟨a, b⟩ := I1 l h hne; exact ⟨by rw [hlive1, a]; simp, b⟩
    · rw [hlive1] at hy
      by_cases e : y = x
      · subst e; rw [hn] at hly; simp at hly
      · simp [e] at hy; exact I2 y l hy hly
  · -- `occ[l]` cannot hold `x` (it is not live), so it was free
    have hfree : occ[l].val = U32.max := by
      rcases ho with ho | ho
      · exact ho
      · exfalso
        have := I1 l hl (by rw [ho]; have := (locOf_lt hlx).1; omega)
        rw [ho, hx] at this; simp at this
    refine ⟨fun l' h hne => ?_, fun y l' hy hly => ?_⟩
    · rw [List.length_set] at h
      by_cases e : l' = l
      · subst e; simp [hxv] at hne ⊢; exact ⟨by rw [hlive1]; simp, hlx⟩
      · rw [List.getElem_set_ne (Ne.symm e)] at hne ⊢
        obtain ⟨a, b⟩ := I1 l' h hne; exact ⟨by rw [hlive1, a]; simp, b⟩
    · rw [hlive1] at hy
      by_cases e : y = x
      · subst e; rw [hlx] at hly; simp at hly; subst hly
        exact ⟨by simp; exact hl, by simp [hxv]⟩
      · simp [e] at hy
        obtain ⟨h', e'⟩ := I2 y l' hy hly
        by_cases e2 : l' = l
        · subst e2; rw [hfree] at e'
          have := (locOf_lt hly).1; omega
        · exact ⟨by simp; exact h', by rw [List.getElem_set_ne (Ne.symm e2)]; exact e'⟩


theorem add_live_ok (live : opt.util.BitSet) (vs : Slice ssa.ValId) (loc occ : Slice Std.U32)
    (hll : loc.val.length ≤ U32.max) (ok' : Bool) (live' : opt.util.BitSet) (occ' : Slice Std.U32)
    (h : opt.regcheck.add_live live vs loc occ = ok (ok', live', occ')) :
    (∀ j, bmem live' j = (bmem live j || decide (j ∈ vs.val.map (·.val)))) ∧
    occ'.val.length = occ.val.length ∧
    (ok' = true → Inv loc.val occ.val live → Inv loc.val occ'.val live') := by
  unfold opt.regcheck.add_live opt.regcheck.add_live_loop at h
  refine loop_ind _ (fun (x : opt.util.BitSet × Slice Std.U32 × Bool × Std.Usize) => vs.val.length - x.2.2.2.val)
    (fun x => x.2.2.2.val ≤ vs.val.length ∧
      (∀ j, bmem x.1 j = (bmem live j || decide (j ∈ (vs.val.take x.2.2.2.val).map (·.val)))) ∧
      x.2.1.val.length = occ.val.length ∧
      (x.2.2.1 = true → Inv loc.val occ.val live → Inv loc.val x.2.1.val x.1))
    (fun (y : Bool × opt.util.BitSet × Slice Std.U32) =>
      (∀ j, bmem y.2.1 j = (bmem live j || decide (j ∈ vs.val.map (·.val)))) ∧
      y.2.2.val.length = occ.val.length ∧ (y.1 = true → Inv loc.val occ.val live → Inv loc.val y.2.2.val y.2.1))
    ?_ _ _ ⟨by simp, fun j => by simp, rfl, fun _ h => h⟩ h
  rintro ⟨l1, o1, b1, k⟩ ⟨hk, hmem, hlen, hinv⟩
  simp only at hk hmem hlen hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.add_live_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok, uncurry_apply_pair] at hy
    · rename_i hge
      simp at hy; subst hy
      have : k.val = vs.val.length := by scalar_tac
      rw [this, List.take_length] at hmem
      exact ⟨hmem, hlen, hinv⟩
  · intro x' hx'
    simp only [opt.regcheck.add_live_loop.body] at hx'
    split at hx'
    · rename_i hlt
      have hk' : k.val < vs.val.length := by scalar_tac
      rw [sidx _ _ hk'] at hx'
      simp only [bind_tc_eq, bind_ok, lift] at hx'
      obtain ⟨l2, hins, hl2⟩ := insert_spec l1 (UScalar.cast .Usize vs.val[k.val])
      rw [hins, bind_ok] at hx'
      simp only [uncurry_apply_pair] at hx'
      rw [bind_eq_ok] at hx'
      obtain ⟨⟨l3, o3, b3⟩, hm, hx'⟩ := hx'
      simp only [uncurry_apply_pair] at hx'
      rw [bind_eq_ok] at hx'
      obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok k k1 hk1
      set xv := vs.val[k.val] with hxv
      have hcx : (UScalar.cast .Usize xv).val = xv.val := cast_usize xv
      rw [hcx] at hl2
      have htake : vs.val.take (k.val + 1) = vs.val.take k.val ++ [xv] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk']; rfl
      -- shape of the step result
      have hxle : xv.val ≤ U32.max := by scalar_tac
      have hres : (∀ j, bmem l3 j = (bmem l1 j || decide (j = xv.val))) ∧
          o3.val.length = o1.val.length ∧ (b3 = true → b1 = true ∧ (Inv loc.val o1.val l1 → Inv loc.val o3.val l3)) := by
        have hl3' : ∀ (hl23 : l3 = l2), ∀ j, bmem l3 j = (bmem l1 j || decide (j = xv.val)) := by
          intro hl23 j; rw [hl23, hl2]
        have easy : ∀ (hocc : (bmem l1 xv.val = true) ∨ (bmem l1 xv.val = false ∧ locOf loc.val xv.val = none)),
            l3 = l2 → o3 = o1 → b3 = b1 → (∀ j, bmem l3 j = (bmem l1 j || decide (j = xv.val))) ∧
            o3.val.length = o1.val.length ∧ (b3 = true → b1 = true ∧ (Inv loc.val o1.val l1 → Inv loc.val o3.val l3)) := by
          intro hocc e1 e2 e3
          refine ⟨hl3' e1, by rw [e2], fun hb => ⟨e3 ▸ hb, fun hi => ?_⟩⟩
          rw [e2]
          apply add_one_inv loc.val o1.val l1 l3 xv.val o1.val hll (hl3' e1) hi
          rcases hocc with h | ⟨h, hn⟩
          · exact Or.inl ⟨h, rfl⟩
          · exact Or.inr (Or.inl ⟨h, hn, rfl⟩)
        by_cases hb : bmem l1 xv.val = true
        · rw [iteF (by simp [hb])] at hm; simp at hm; obtain ⟨e1, e2, e3⟩ := hm
          exact easy (Or.inl hb) e1.symm e2.symm e3.symm
        · simp at hb
          rw [iteT (by simp [hb])] at hm
          by_cases hxl : UScalar.cast .Usize xv < Slice.len loc
          · rw [iteT hxl] at hm
            have hxl' : xv.val < loc.val.length := by rw [← hcx]; scalar_tac
            rw [sidx _ _ (by rw [hcx]; exact hxl'), bind_ok] at hm
            simp only [hcx] at hm
            by_cases hn : loc.val[xv.val] != opt.regcheck.LOC_NONE
            · rw [iteT hn] at hm
              have hn' : loc.val[xv.val].val ≠ U32.max := by
                rw [← none_val]; intro e; simp [UScalar.eq_of_val_eq e] at hn
              have hloc := locOf_some hxl' hn'
              try simp only [lift, bind_ok, bind_tc_eq] at hm
              rw [bind_eq_ok] at hm; obtain ⟨o, ho, hm⟩ := hm
              obtain ⟨hol, rfl⟩ := sidx_ok _ _ _ ho
              rw [cast_usize] at hol
              rw [bind_eq_ok] at hm; obtain ⟨⟨l4, b4⟩, hm4, hm⟩ := hm
              simp only [uncurry_apply_pair, bind_ok] at hm
              rw [bind_eq_ok] at hm; obtain ⟨s5, hs5, hm⟩ := hm
              simp at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
              obtain ⟨-, hs5v⟩ := update_ok _ _ _ _ hs5
              have hol' : loc.val[xv.val].val < o1.val.length := hol
              have hl4 : l4 = l2 ∧ (b4 = true → b1 = true ∧
                  ((o1.val[loc.val[xv.val].val]'hol').val = U32.max ∨
                   (o1.val[loc.val[xv.val].val]'hol').val = xv.val)) := by
                simp only [cast_usize] at hm4
                split at hm4
                · rename_i hne
                  split at hm4
                  · simp at hm4; obtain ⟨rfl, rfl⟩ := hm4; exact ⟨rfl, fun h => by simp at h⟩
                  · rename_i heq
                    rw [bind_ok] at hm4
                    simp at hm4; obtain ⟨rfl, rfl⟩ := hm4
                    refine ⟨rfl, fun h => ⟨h, Or.inr ?_⟩⟩
                    simp at heq; exact heq
                · rename_i heq; simp at hm4; obtain ⟨rfl, rfl⟩ := hm4
                  refine ⟨rfl, fun h => ⟨h, Or.inl ?_⟩⟩
                  simp at heq; rw [← none_val, ← heq]
              obtain ⟨hl42, hb4⟩ := hl4
              subst hl42
              refine ⟨hl3' rfl, by rw [hs5v, List.length_set], fun hb' => ⟨(hb4 hb').1, fun hi => ?_⟩⟩
              rw [hs5v]
              apply add_one_inv loc.val o1.val l1 l4 xv.val _ hll (hl3' rfl) hi
              refine Or.inr (Or.inr ⟨hb, loc.val[xv.val].val, hol', hloc, (hb4 hb').2,
                UScalar.cast .U32 (UScalar.cast .Usize xv), by rw [cast_u32 _ (by rw [hcx]; exact hxle), hcx], ?_⟩)
              simp only [cast_usize]
            · rw [iteF hn] at hm; simp at hm; obtain ⟨e1, e2, e3⟩ := hm
              refine easy (Or.inr ⟨hb, locOf_none ?_⟩) e1.symm e2.symm e3.symm
              rintro ⟨-, h1, h2⟩; apply h2; simp at hn; rw [hn, none_val]
          · rw [iteF hxl] at hm; simp at hm; obtain ⟨e1, e2, e3⟩ := hm
            refine easy (Or.inr ⟨hb, locOf_none ?_⟩) e1.symm e2.symm e3.symm
            rintro ⟨h1, -⟩; apply hxl; rw [← hcx] at h1; scalar_tac
      obtain ⟨hm3, hl3, hi3⟩ := hres
      refine ⟨⟨by simp; omega, fun j => ?_, by rw [hl3, hlen], fun hb hi0 => (hi3 hb).2 (hinv (hi3 hb).1 hi0)⟩, by simp; omega⟩
      · rw [hm3, hmem, hk1v, htake]; simp [List.map_append, Bool.or_assoc]
    · simp at hx'


theorem occupy_all_ok (live : opt.util.BitSet) (loc occ : Slice Std.U32)
    (hll : loc.val.length ≤ U32.max) (hfree : ∀ l (h : l < occ.val.length), occ.val[l].val = U32.max)
    (ok' : Bool) (occ' : Slice Std.U32) (h : opt.regcheck.occupy_all live loc occ = ok (ok', occ')) :
    occ'.val.length = occ.val.length ∧ (ok' = true → Inv loc.val occ'.val live) := by
  unfold opt.regcheck.occupy_all opt.regcheck.occupy_all_loop at h
  refine loop_ind _ (fun (x : Slice Std.U32 × Bool × Std.Usize) => loc.val.length - x.2.2.val)
    (fun x => x.2.2.val ≤ loc.val.length ∧ x.1.val.length = occ.val.length ∧
      (x.2.1 = true →
        (∀ l (h : l < x.1.val.length), x.1.val[l].val ≠ U32.max →
          x.1.val[l].val < x.2.2.val ∧ bmem live x.1.val[l].val = true ∧ locOf loc.val x.1.val[l].val = some l) ∧
        (∀ y l, y < x.2.2.val → bmem live y = true → locOf loc.val y = some l →
          ∃ h : l < x.1.val.length, x.1.val[l].val = y)))
    (fun (y : Bool × Slice Std.U32) => y.2.val.length = occ.val.length ∧ (y.1 = true → Inv loc.val y.2.val live))
    ?_ _ _ ⟨by simp, rfl, fun _ => ⟨fun l h hne => absurd (hfree l h) hne, fun y l hy => by simp at hy⟩⟩ h
  rintro ⟨o1, b1, x⟩ ⟨hx, hlen, hinv⟩
  simp only at hx hlen hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.occupy_all_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok, uncurry_apply_pair] at hy
    · rename_i hge
      simp at hy; subst hy
      have hxe : x.val = loc.val.length := by scalar_tac
      refine ⟨hlen, fun hb => ?_⟩
      obtain ⟨I1, I2⟩ := hinv hb
      refine ⟨fun l h hne => (I1 l h hne).2, fun y l hy hly => I2 y l ?_ hy hly⟩
      rw [hxe]; exact (locOf_lt hly).1
  · intro x' hx'
    simp only [opt.regcheck.occupy_all_loop.body] at hx'
    split at hx'
    · rename_i hlt
      have hxl : x.val < loc.val.length := by scalar_tac
      rw [contains_eq, bind_ok] at hx'
      rw [bind_eq_ok] at hx'
      obtain ⟨⟨o3, b3⟩, hm, hx'⟩ := hx'
      simp only [uncurry_apply_pair] at hx'
      rw [bind_eq_ok] at hx'
      obtain ⟨x1, hx1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hx1v := add1_ok x x1 hx1
      refine ⟨⟨by simp; omega, ?_, ?_⟩, by simp; omega⟩
      · split at hm
        · rw [sidx _ _ hxl, bind_ok] at hm
          split at hm
          · simp only [lift, bind_ok] at hm
            rw [bind_eq_ok] at hm; obtain ⟨o, ho, hm⟩ := hm
            obtain ⟨hol, rfl⟩ := sidx_ok _ _ _ ho
            rw [bind_eq_ok] at hm; obtain ⟨b4, -, hm⟩ := hm
            rw [bind_eq_ok] at hm; obtain ⟨s5, hs5, hm⟩ := hm
            simp at hm; obtain ⟨rfl, rfl⟩ := hm
            rw [(update_ok _ _ _ _ hs5).2, List.length_set]; exact hlen
          · simp at hm; obtain ⟨rfl, rfl⟩ := hm; exact hlen
        · simp at hm; obtain ⟨rfl, rfl⟩ := hm; exact hlen
      · intro hb3
        dsimp only at hb3 ⊢
        rw [hx1v]
        have hxle : x.val ≤ U32.max := by omega
        split at hm
        · rename_i hbx
          rw [sidx _ _ hxl, bind_ok] at hm
          split at hm
          · rename_i hn
            have hn' : loc.val[x.val].val ≠ U32.max := by
              rw [← none_val]; intro e; simp [UScalar.eq_of_val_eq e] at hn
            have hloc := locOf_some hxl hn'
            simp only [lift, bind_ok] at hm
            rw [bind_eq_ok] at hm; obtain ⟨o, ho, hm⟩ := hm
            obtain ⟨hol, rfl⟩ := sidx_ok _ _ _ ho
            rw [cast_usize] at hol
            rw [bind_eq_ok] at hm; obtain ⟨b4, hb4, hm⟩ := hm
            rw [bind_eq_ok] at hm; obtain ⟨s5, hs5, hm⟩ := hm
            simp at hm; obtain ⟨rfl, rfl⟩ := hm
            have hs5v := (update_ok _ _ _ _ hs5).2
            simp only [cast_usize] at hs5v
            -- the slot was free
            have hfr : b1 = true ∧ (o1.val[loc.val[x.val].val]'hol).val = U32.max := by
              simp only [cast_usize] at hb4
              split at hb4
              · rename_i hne
                split at hb4
                · simp at hb4; subst hb4; simp at hb3
                · rename_i heq; simp at hb4; subst hb4
                  exfalso
                  have := ((hinv hb3).1 _ hol (by rw [← none_val]; intro e; simp [UScalar.eq_of_val_eq e] at hne)).1
                  simp at heq; rw [heq] at this; omega
              · rename_i heq; simp at hb4; subst hb4
                exact ⟨hb3, by simp at heq; rw [← none_val, ← heq]⟩
            obtain ⟨I1, I2⟩ := hinv hfr.1
            have hxv := cast_u32 x hxle
            constructor
            · intro l h hne
              have h' : l < o1.val.length := by rw [hs5v, List.length_set] at h; exact h
              have hg : s5.val[l] = (o1.val.set loc.val[x.val].val (UScalar.cast .U32 x))[l]'(by simpa using h') := by
                simp only [hs5v]
              rw [hg] at hne ⊢
              clear hg
              by_cases e : l = loc.val[x.val].val
              · subst e; simp [hxv] at hne ⊢
                exact ⟨hbx, hloc⟩
              · rw [List.getElem_set_ne (Ne.symm e)] at hne ⊢
                obtain ⟨a, b, c⟩ := I1 l h' hne; exact ⟨by omega, b, c⟩
            · intro y l hy hby hly
              rw [hs5v]
              by_cases e : y = x.val
              · subst e; rw [hloc] at hly; simp at hly; subst hly
                exact ⟨by simp; exact hol, by simp [hxv]⟩
              · obtain ⟨h', e'⟩ := I2 y l (by omega) hby hly
                by_cases e2 : l = loc.val[x.val].val
                · subst e2; rw [hfr.2] at e'; omega
                · exact ⟨by simp; exact h', by rw [List.getElem_set_ne (Ne.symm e2)]; exact e'⟩
          · rename_i hn
            simp at hm; obtain ⟨rfl, rfl⟩ := hm
            obtain ⟨I1, I2⟩ := hinv hb3
            refine ⟨fun l h hne => ?_, fun y l hy hby hly => ?_⟩
            · obtain ⟨a, b, c⟩ := I1 l h hne; exact ⟨by omega, b, c⟩
            · by_cases e : y = x.val
              · subst e; simp at hn
                rw [locOf_none (by rintro ⟨-, h1, h2⟩; apply h2; rw [hn, none_val])] at hly; simp at hly
              · exact I2 y l (by omega) hby hly
        · rename_i hbx
          simp at hm; obtain ⟨rfl, rfl⟩ := hm
          obtain ⟨I1, I2⟩ := hinv hb3
          refine ⟨fun l h hne => ?_, fun y l hy hby hly => ?_⟩
          · obtain ⟨a, b, c⟩ := I1 l h hne; exact ⟨by omega, b, c⟩
          · by_cases e : y = x.val
            · subst e; simp at hbx; rw [hbx] at hby; simp at hby
            · exact I2 y l (by omega) hby hly
    · simp at hx'


theorem collides_ok (st : opt.util.BitSet) (dv : Std.Usize) (dl : Std.U32) (loc : Slice Std.U32) (c : Bool)
    (h : opt.regcheck.collides st dv dl loc = ok c) (hc : c = false) :
    ∀ x (hx : x < loc.val.length), x ≠ dv.val → bmem st x = true → loc.val[x] ≠ dl := by
  unfold opt.regcheck.collides opt.regcheck.collides_loop at h
  refine loop_ind _ (fun (z : Std.Usize × Bool) => loc.val.length - z.1.val)
    (fun z => z.1.val ≤ loc.val.length ∧ (z.2 = false →
      ∀ x (hx : x < loc.val.length), x < z.1.val → x ≠ dv.val → bmem st x = true → loc.val[x] ≠ dl))
    (fun c => c = false → ∀ x (hx : x < loc.val.length), x ≠ dv.val → bmem st x = true → loc.val[x] ≠ dl)
    ?_ _ _ ⟨by simp, fun _ x _ h => by simp at h⟩ h hc
  rintro ⟨x, c1⟩ ⟨hx, hinv⟩
  simp only at hx hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.collides_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · simp at hy; subst hy
      intro hc' z hz hne hb
      exact hinv hc' z hz (by scalar_tac) hne hb
  · intro x' hx'
    simp only [opt.regcheck.collides_loop.body] at hx'
    split at hx'
    · rename_i hlt
      have hxl : x.val < loc.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'
      obtain ⟨c2, hm, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'
      obtain ⟨x1, hx1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hx1v := add1_ok x x1 hx1
      refine ⟨⟨by simp; omega, fun hc2 z hz hzx hne hb => ?_⟩, by simp; omega⟩
      simp only at hc2 hzx
      have step : c2 = false → c1 = false ∧ (x.val ≠ dv.val → bmem st x.val = true → loc.val[x.val] ≠ dl) := by
        intro hc2
        split at hm
        · rename_i hne'
          rw [contains_eq, bind_ok] at hm
          split at hm
          · rw [sidx _ _ hxl, bind_ok] at hm
            split at hm
            · simp at hm; rw [hm] at hc2; simp at hc2
            · rename_i hneq; simp at hm; subst hm
              exact ⟨hc2, fun _ _ => hneq⟩
          · rename_i hb'; simp at hm; subst hm
            exact ⟨hc2, fun _ hb2 => by simp_all⟩
        · rename_i heq; simp at hm; subst hm
          exact ⟨hc2, fun hne2 => by simp at heq; exact absurd (by scalar_tac) hne2⟩
      obtain ⟨hc1, hx0⟩ := step hc2
      rw [hx1v] at hzx
      by_cases e : z = x.val
      · subst e; exact hx0 hne hb
      · exact hinv hc1 z hz (by omega) hne hb
    · simp at hx'


/-! ## Error codes -/

theorem c_ok : opt.regcheck.INTERF_OK = 0#u8 := by unfold opt.regcheck.INTERF_OK; rfl
theorem c_live_out : opt.regcheck.INTERF_LIVE_OUT = 1#u8 := by unfold opt.regcheck.INTERF_LIVE_OUT; rfl
theorem c_term : opt.regcheck.INTERF_TERM = 2#u8 := by unfold opt.regcheck.INTERF_TERM; rfl
theorem c_def_live : opt.regcheck.INTERF_DEF_LIVE = 3#u8 := by unfold opt.regcheck.INTERF_DEF_LIVE; rfl
theorem c_def_side : opt.regcheck.INTERF_DEF_SIDE = 4#u8 := by unfold opt.regcheck.INTERF_DEF_SIDE; rfl
theorem c_def_def : opt.regcheck.INTERF_DEF_DEF = 5#u8 := by unfold opt.regcheck.INTERF_DEF_DEF; rfl
theorem c_call : opt.regcheck.INTERF_CALL = 6#u8 := by unfold opt.regcheck.INTERF_CALL; rfl
theorem c_operand : opt.regcheck.INTERF_OPERAND = 7#u8 := by unfold opt.regcheck.INTERF_OPERAND; rfl
theorem c_side : opt.regcheck.INTERF_SIDE = 8#u8 := by unfold opt.regcheck.INTERF_SIDE; rfl
theorem c_param_live : opt.regcheck.INTERF_PARAM_LIVE = 9#u8 := by unfold opt.regcheck.INTERF_PARAM_LIVE; rfl
theorem c_param_param : opt.regcheck.INTERF_PARAM_PARAM = 10#u8 := by unfold opt.regcheck.INTERF_PARAM_PARAM; rfl

/-- The first-error-wins update `if e == OK { e = code }`. -/
theorem first_err (e code : Std.U8) (hc : code ≠ 0#u8) (e' : Std.U8)
    (h : (if e = opt.regcheck.INTERF_OK then ok code else ok e : Result Std.U8) = ok e') :
    e' = 0#u8 → False := by
  rw [c_ok] at h
  split at h <;> simp at h <;> subst h <;> intro h' <;> simp_all

theorem check_params_inner_ok (params : Slice ssa.ValId) (loc : Slice Std.U32) (e : Std.U8) (pl : Std.U32)
    (pj : Std.Usize) (e' : Std.U8) (h : opt.regcheck.check_params_loop0_loop0 params loc e pl pj = ok e')
    (he : e' = 0#u8) : e = 0#u8 ∧ ∀ q (hq : q < params.val.length), pj.val ≤ q →
      ∃ hv : params.val[q].val < loc.val.length, loc.val[params.val[q].val] ≠ pl := by
  unfold opt.regcheck.check_params_loop0_loop0 at h
  refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => params.val.length - z.2.val)
    (fun z => (z.1 = 0#u8 → e = 0#u8 ∧ ∀ q (hq : q < params.val.length), pj.val ≤ q → q < z.2.val →
      ∃ hv : params.val[q].val < loc.val.length, loc.val[params.val[q].val] ≠ pl) ∧ pj.val ≤ z.2.val)
    (fun e2 => e2 = 0#u8 → e = 0#u8 ∧ ∀ q (hq : q < params.val.length), pj.val ≤ q →
      ∃ hv : params.val[q].val < loc.val.length, loc.val[params.val[q].val] ≠ pl)
    ?_ _ _ ⟨fun h0 => ⟨h0, fun q _ h1 h2 => by simp at h2; omega⟩, le_rfl⟩ h he
  rintro ⟨e1, p1⟩ ⟨hinv, hp⟩
  simp only at hinv hp
  constructor
  · intro y hy
    simp only [opt.regcheck.check_params_loop0_loop0.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      intro h0; obtain ⟨a, b⟩ := hinv h0
      exact ⟨a, fun q hq h1 => b q hq h1 (by scalar_tac)⟩
  · intro x' hx'
    simp only [opt.regcheck.check_params_loop0_loop0.body] at hx'
    split at hx'
    · rename_i hlt
      have hpl : p1.val < params.val.length := by scalar_tac
      rw [sidx _ _ hpl] at hx'
      simp only [bind_ok, lift] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨i2, hi2, hx'⟩ := hx'
      obtain ⟨hil, rfl⟩ := sidx_ok _ _ _ hi2
      rw [cast_usize] at hil
      rw [bind_eq_ok] at hx'; obtain ⟨e2, he2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨p2, hp2, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hp2v := add1_ok _ _ hp2
      refine ⟨⟨fun h0 => ?_, by simp; omega⟩, by simp; omega⟩
      simp only at h0 ⊢
      have : e1 = 0#u8 ∧ loc.val[params.val[p1.val].val] ≠ pl := by
        simp only [cast_usize] at he2
        split at he2
        · rw [c_param_param] at he2; exact absurd h0 (first_err e1 10#u8 (by decide) e2 he2)
        · rename_i hne; simp at he2; subst he2; exact ⟨h0, hne⟩
      obtain ⟨a, b⟩ := hinv this.1
      refine ⟨a, fun q hq h1 h2 => ?_⟩
      rw [hp2v] at h2
      by_cases e : q = p1.val
      · subst e; exact ⟨hil, this.2⟩
      · exact b q hq h1 (by omega)
    · simp at hx'


/-- What `check_params` guarantees for parameter `i`. -/
def ParamOK (params : List ssa.ValId) (loc occ : List Std.U32) (i : Nat) (hi : i < params.length) : Prop :=
  ∃ hv : params[i].val < loc.length, loc[params[i].val].val ≠ U32.max →
    (∃ hl : loc[params[i].val].val < occ.length,
      occ[loc[params[i].val].val].val = U32.max ∨ occ[loc[params[i].val].val].val = params[i].val) ∧
    ∀ q (hq : q < params.length), i < q →
      ∃ hv' : params[q].val < loc.length, loc[params[q].val] ≠ loc[params[i].val]

theorem check_params_ok (params : Slice ssa.ValId) (loc occ : Slice Std.U32) (e : Std.U8)
    (h : opt.regcheck.check_params params loc occ = ok e) (he : e = 0#u8) :
    ∀ i (hi : i < params.val.length), ParamOK params.val loc.val occ.val i hi := by
  unfold opt.regcheck.check_params opt.regcheck.check_params_loop0 at h
  rw [c_ok] at h
  refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => params.val.length - z.2.val)
    (fun z => z.1 = 0#u8 → ∀ i (hi : i < params.val.length), i < z.2.val → ParamOK params.val loc.val occ.val i hi)
    (fun e2 => e2 = 0#u8 → ∀ i (hi : i < params.val.length), ParamOK params.val loc.val occ.val i hi)
    ?_ _ _ (fun _ i _ h => by simp at h) h he
  rintro ⟨e1, p1⟩ hinv
  simp only at hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.check_params_loop0.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok, uncurry_apply_pair] at hy
      obtain ⟨_, _, _, _, _, _, hy⟩ := hy
      split at hy <;> simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      intro h0 i hi; exact hinv h0 i hi (by scalar_tac)
  · intro x' hx'
    simp only [opt.regcheck.check_params_loop0.body] at hx'
    split at hx'
    · rename_i hlt
      have hpl : p1.val < params.val.length := by scalar_tac
      rw [sidx _ _ hpl] at hx'
      simp only [bind_ok, lift] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨pl, hplv, hx'⟩ := hx'
      obtain ⟨hil, rfl⟩ := sidx_ok _ _ _ hplv
      rw [cast_usize] at hil
      split at hx'
      · rename_i hn
        have hn' : (loc.val[params.val[p1.val].val]).val ≠ U32.max := by
          rw [← none_val]; intro e; simp [cast_usize, UScalar.eq_of_val_eq e] at hn
        simp only [cast_usize, bind_ok, lift] at hx'
        rw [bind_eq_ok] at hx'; obtain ⟨o, ho, hx'⟩ := hx'
        obtain ⟨hol, rfl⟩ := sidx_ok _ _ _ ho
        rw [bind_eq_ok] at hx'; obtain ⟨e2, he2, hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨pj, hpj, hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨e3, he3, hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨p2, hp2, hx'⟩ := hx'
        simp at hx'; subst hx'
        have hp2v := add1_ok _ _ hp2
        have hpjv := add1_ok _ _ hpj
        refine ⟨fun h0 i hi hi2 => ?_, by simp; omega⟩
        simp only at h0 hi2
        obtain ⟨he2', hrest⟩ := check_params_inner_ok params loc e2 _ pj e3 he3 h0
        have hocc : (occ.val[loc.val[params.val[p1.val].val].val]'(by simpa using hol)).val = U32.max ∨
            (occ.val[loc.val[params.val[p1.val].val].val]'(by simpa using hol)).val = params.val[p1.val].val := by
          split at he2
          · rename_i hne
            split at he2
            · rw [c_param_live] at he2; exact absurd he2' (first_err e1 9#u8 (by decide) e2 he2)
            · rename_i heq; simp at he2; right; simp at heq; exact heq
          · rename_i heq; simp at he2; left; simp at heq; rw [← none_val]; exact heq
        have he1 : e1 = 0#u8 := by
          split at he2
          · split at he2
            · rw [c_param_live] at he2; exact absurd he2' (first_err e1 9#u8 (by decide) e2 he2)
            · simp at he2; rw [he2]; exact he2'
          · simp at he2; rw [he2]; exact he2'
        rw [hp2v] at hi2
        by_cases e : i = p1.val
        · subst e
          refine ⟨hil, fun _ => ⟨⟨by simpa using hol, hocc⟩, fun q hq hiq => ?_⟩⟩
          obtain ⟨hv, hne⟩ := hrest q hq (by rw [hpjv]; omega)
          exact ⟨hv, by simpa using hne⟩
        · exact hinv he1 i hi (by omega)
      · rename_i hn
        rw [bind_eq_ok] at hx'; obtain ⟨p2, hp2, hx'⟩ := hx'
        simp at hx'; subst hx'
        have hp2v := add1_ok _ _ hp2
        refine ⟨fun h0 i hi hi2 => ?_, by simp; omega⟩
        simp only at h0 hi2
        rw [hp2v] at hi2
        by_cases e : i = p1.val
        · subst e
          refine ⟨hil, fun hne => absurd ?_ hne⟩
          simp at hn; rw [← none_val]; simpa using hn
        · exact hinv h0 i hi (by omega)
    · simp at hx'

end BeamcCore.Opt.InterfProofs
