/-
Interference check, part 3: one instruction (`check_instr`).
-/
import BeamcProofs.Opt.Interf.Occupancy

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.InterfProofs
open BeamcCore.Opt

/-! ## `check_instr`: the definitions of one instruction -/

theorem defdef_inner_ok (loc : Slice Std.U32) (e : Std.U8) (ds : alloc.vec.Vec ssa.ValId) (dl : Std.U32)
    (pj : Std.Usize) (e' : Std.U8) (h : opt.regcheck.check_instr_loop0_loop0 loc e ds dl pj = ok e')
    (he : e' = 0#u8) : e = 0#u8 ∧ ∀ q (hq : q < ds.val.length), pj.val ≤ q →
      ∃ hv : ds.val[q].val < loc.val.length, loc.val[ds.val[q].val] ≠ dl := by
  unfold opt.regcheck.check_instr_loop0_loop0 at h
  refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => ds.val.length - z.2.val)
    (fun z => (z.1 = 0#u8 → e = 0#u8 ∧ ∀ q (hq : q < ds.val.length), pj.val ≤ q → q < z.2.val →
      ∃ hv : ds.val[q].val < loc.val.length, loc.val[ds.val[q].val] ≠ dl) ∧ pj.val ≤ z.2.val)
    (fun e2 => e2 = 0#u8 → e = 0#u8 ∧ ∀ q (hq : q < ds.val.length), pj.val ≤ q →
      ∃ hv : ds.val[q].val < loc.val.length, loc.val[ds.val[q].val] ≠ dl)
    ?_ _ _ ⟨fun h0 => ⟨h0, fun q _ h1 h2 => by simp at h2; omega⟩, le_rfl⟩ h he
  rintro ⟨e1, p1⟩ ⟨hinv, hp⟩
  simp only at hinv hp
  constructor
  · intro y hy
    simp only [opt.regcheck.check_instr_loop0_loop0.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      intro h0; obtain ⟨a, b⟩ := hinv h0
      exact ⟨a, fun q hq h1 => b q hq h1 (by scalar_tac)⟩
  · intro x' hx'
    simp only [opt.regcheck.check_instr_loop0_loop0.body] at hx'
    split at hx'
    · rename_i hlt
      have hpl : p1.val < ds.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨vi, hvi, hx'⟩ := hx'
      obtain ⟨hvil, hvi'⟩ := vidx_ok _ _ _ hvi
      subst hvi'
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
      have : e1 = 0#u8 ∧ loc.val[ds.val[p1.val].val] ≠ dl := by
        simp only [cast_usize] at he2
        split at he2
        · rw [c_def_def] at he2; exact absurd h0 (first_err e1 5#u8 (by decide) e2 he2)
        · rename_i hne; simp at he2; subst he2; exact ⟨h0, hne⟩
      obtain ⟨a, b⟩ := hinv this.1
      refine ⟨a, fun q hq h1 h2 => ?_⟩
      rw [hp2v] at h2
      by_cases e : q = p1.val
      · subst e; exact ⟨hil, this.2⟩
      · exact b q hq h1 (by omega)
    · simp at hx'

/-- What the definition checks guarantee for definition `d` of an instruction. -/
def DefOK (ds : List ssa.ValId) (loc occ : List Std.U32) (live_in : List opt.util.BitSet)
    (side : Option ssa.BlockId) (d : Nat) (hd : d < ds.length) : Prop :=
  ∃ hv : ds[d].val < loc.length, loc[ds[d].val].val ≠ U32.max →
    (∃ hl : loc[ds[d].val].val < occ.length,
      occ[loc[ds[d].val].val].val = U32.max ∨ occ[loc[ds[d].val].val].val = ds[d].val) ∧
    (∀ t, side = some t → ∃ ht : t.val < live_in.length,
      ∀ x (hx : x < loc.length), x ≠ ds[d].val → bmem live_in[t.val] x = true → loc[x] ≠ loc[ds[d].val]) ∧
    ∀ q (hq : q < ds.length), d < q →
      ∃ hv' : ds[q].val < loc.length, loc[ds[q].val] ≠ loc[ds[d].val]


theorem defs_loop_ok (loc : Slice Std.U32) (live_in : Slice opt.util.BitSet) (occ : Slice Std.U32)
    (side : Option ssa.BlockId) (ds : alloc.vec.Vec ssa.ValId) (e' : Std.U8)
    (h : opt.regcheck.check_instr_loop0 loc live_in occ opt.regcheck.INTERF_OK side ds 0#usize = ok e')
    (he : e' = 0#u8) :
    ∀ d (hd : d < ds.val.length), DefOK ds.val loc.val occ.val live_in.val side d hd := by
  unfold opt.regcheck.check_instr_loop0 at h
  rw [c_ok] at h
  refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => ds.val.length - z.2.val)
    (fun z => z.1 = 0#u8 → ∀ d (hd : d < ds.val.length), d < z.2.val → DefOK ds.val loc.val occ.val live_in.val side d hd)
    (fun e2 => e2 = 0#u8 → ∀ d (hd : d < ds.val.length), DefOK ds.val loc.val occ.val live_in.val side d hd)
    ?_ _ _ (fun _ i _ h => by simp at h) h he
  rintro ⟨e1, p1⟩ hinv
  simp only at hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.check_instr_loop0.body] at hy
    split at hy
    · try simp only [bind_tc_eq] at hy
      rw [bind_eq_ok] at hy; obtain ⟨_, _, hy⟩ := hy
      simp only [lift, bind_ok] at hy
      rw [bind_eq_ok] at hy; obtain ⟨_, _, hy⟩ := hy
      split at hy <;> simp [bind_tc_eq, bind_eq_ok, uncurry_apply_pair] at hy
    · rename_i hge; simp at hy; subst hy
      intro h0 i hi; exact hinv h0 i hi (by scalar_tac)
  · intro x' hx'
    simp only [opt.regcheck.check_instr_loop0.body] at hx'
    split at hx'
    · rename_i hlt
      have hpl : p1.val < ds.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨vi, hvi, hx'⟩ := hx'
      obtain ⟨hvil, hvi'⟩ := vidx_ok _ _ _ hvi
      subst hvi'
      simp only [bind_ok, lift] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨dl, hdl, hx'⟩ := hx'
      obtain ⟨hil, hdl'⟩ := sidx_ok _ _ _ hdl
      subst hdl'
      rw [cast_usize] at hil
      split at hx'
      · rename_i hn
        have hn' : (loc.val[ds.val[p1.val].val]).val ≠ U32.max := by
          rw [← none_val]; intro e; simp [cast_usize, UScalar.eq_of_val_eq e] at hn
        simp only [cast_usize, bind_ok, lift] at hx'
        rw [bind_eq_ok] at hx'; obtain ⟨o, ho, hx'⟩ := hx'
        obtain ⟨hol, ho'⟩ := sidx_ok _ _ _ ho
        subst ho'
        rw [bind_eq_ok] at hx'; obtain ⟨e2, he2, hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨e3, he3, hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨pj, hpj, hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨e4, he4, hx'⟩ := hx'
        rw [bind_eq_ok] at hx'; obtain ⟨p2, hp2, hx'⟩ := hx'
        simp at hx'; subst hx'
        have hp2v := add1_ok _ _ hp2
        have hpjv := add1_ok _ _ hpj
        refine ⟨fun h0 i hi hi2 => ?_, by simp; omega⟩
        simp only at h0 hi2
        obtain ⟨he3', hrest⟩ := defdef_inner_ok loc e3 ds _ pj e4 he4 h0
        -- the side-exit check
        have hside : e2 = 0#u8 ∧ ∀ t, side = some t → ∃ ht : t.val < live_in.val.length,
            ∀ x (hx : x < loc.val.length), x ≠ ds.val[p1.val].val → bmem live_in.val[t.val] x = true →
              loc.val[x] ≠ loc.val[ds.val[p1.val].val] := by
          cases side with
          | none => simp at he3; subst he3; exact ⟨he3', fun t h => by simp at h⟩
          | some t =>
            simp only [lift, bind_ok] at he3
            rw [bind_eq_ok] at he3; obtain ⟨bs, hbs, he3⟩ := he3
            obtain ⟨htl, hbs'⟩ := sidx_ok _ _ _ hbs
            subst hbs'
            rw [bind_eq_ok] at he3; obtain ⟨c, hc, he3⟩ := he3
            split at he3
            · rw [c_def_side] at he3; exact absurd he3' (first_err e2 4#u8 (by decide) e3 he3)
            · rename_i hcf; simp at he3; subst he3
              refine ⟨he3', fun t' ht' => ?_⟩
              simp at ht'; subst ht'
              rw [cast_usize] at htl
              refine ⟨htl, fun x hx hne hb => ?_⟩
              have := collides_ok _ _ _ _ c hc (by simpa using hcf) x hx (by simpa using hne) (by simpa using hb)
              simpa using this
        obtain ⟨he2', hsd⟩ := hside
        have hocc : e1 = 0#u8 ∧ ((occ.val[loc.val[ds.val[p1.val].val].val]'(by simpa using hol)).val = U32.max ∨
            (occ.val[loc.val[ds.val[p1.val].val].val]'(by simpa using hol)).val = ds.val[p1.val].val) := by
          split at he2
          · rename_i hne
            try simp only [bind_ok, lift] at he2
            split at he2
            · rw [c_def_live] at he2; exact absurd he2' (first_err e1 3#u8 (by decide) e2 he2)
            · rename_i heq; simp at he2; subst he2; refine ⟨he2', Or.inr ?_⟩; simp at heq; simpa using heq
          · rename_i heq; simp at he2; subst he2; refine ⟨he2', Or.inl ?_⟩; simp at heq; rw [← none_val]; simpa using heq
        rw [hp2v] at hi2
        by_cases e : i = p1.val
        · subst e
          refine ⟨hil, fun _ => ⟨⟨by simpa using hol, hocc.2⟩, hsd, fun q hq hiq => ?_⟩⟩
          obtain ⟨hv, hne⟩ := hrest q hq (by rw [hpjv]; omega)
          exact ⟨hv, by simpa using hne⟩
        · exact hinv hocc.1 i hi (by omega)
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


def dsN (ds : alloc.vec.Vec ssa.ValId) : List Nat := ds.val.map (·.val)

theorem clear_loop_ok (ds : alloc.vec.Vec ssa.ValId) (across across' : opt.util.BitSet)
    (h : opt.regcheck.check_instr_loop1 ds 0#usize across = ok across') :
    ∀ j, bmem across' j = (bmem across j && decide (j ∉ dsN ds)) := by
  unfold opt.regcheck.check_instr_loop1 at h
  refine loop_ind _ (fun (z : Std.Usize × opt.util.BitSet) => ds.val.length - z.1.val)
    (fun z => z.1.val ≤ ds.val.length ∧ ∀ j, bmem z.2 j = (bmem across j && decide (j ∉ (ds.val.take z.1.val).map (·.val))))
    (fun a => ∀ j, bmem a j = (bmem across j && decide (j ∉ dsN ds)))
    ?_ _ _ ⟨by simp, fun j => by simp⟩ h
  rintro ⟨d, a⟩ ⟨hd, hinv⟩
  simp only at hd hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.check_instr_loop1.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      have : d.val = ds.val.length := by scalar_tac
      intro j; rw [hinv, this, List.take_length]; rfl
  · intro x' hx'
    simp only [opt.regcheck.check_instr_loop1.body] at hx'
    split at hx'
    · rename_i hlt
      have hpl : d.val < ds.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨vi, hvi, hx'⟩ := hx'
      obtain ⟨hvil, hvi'⟩ := vidx_ok _ _ _ hvi
      subst hvi'
      simp only [bind_ok, lift] at hx'
      obtain ⟨a2, ha2, ha2v⟩ := clear_spec a (UScalar.cast .Usize ds.val[d.val])
      rw [ha2, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨d1, hd1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hd1v := add1_ok _ _ hd1
      refine ⟨⟨by simp; omega, fun j => ?_⟩, by simp; omega⟩
      simp only
      rw [ha2v, hinv, hd1v, cast_usize]
      have ht : (ds.val.take (d.val+1)).map (·.val) = (ds.val.take d.val).map (·.val) ++ [ds.val[d.val].val] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hpl]; simp only [Option.toList_some, List.map_append,
          List.map_cons, List.map_nil]
      rw [ht]
      by_cases e1 : j ∈ (ds.val.take d.val).map (·.val) <;> by_cases e2 : j = ds.val[d.val].val <;> simp [e1, e2]
    · simp at hx'

theorem spill_loop_ok (is_spill : Slice Bool) (nv : Std.Usize) (e : Std.U8) (across : opt.util.BitSet)
    (e' : Std.U8) (h : opt.regcheck.check_instr_loop2 is_spill nv e across 0#usize = ok e') (he : e' = 0#u8) :
    e = 0#u8 ∧ ∀ x, x < nv.val → bmem across x = true → ∃ hx : x < is_spill.val.length, is_spill.val[x] = true := by
  unfold opt.regcheck.check_instr_loop2 at h
  refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => nv.val - z.2.val)
    (fun z => z.1 = 0#u8 → e = 0#u8 ∧ ∀ x, x < z.2.val → x < nv.val → bmem across x = true →
      ∃ hx : x < is_spill.val.length, is_spill.val[x] = true)
    (fun e2 => e2 = 0#u8 → e = 0#u8 ∧ ∀ x, x < nv.val → bmem across x = true →
      ∃ hx : x < is_spill.val.length, is_spill.val[x] = true)
    ?_ _ _ (fun h0 => ⟨h0, fun x hx => by simp at hx⟩) h he
  rintro ⟨e1, x⟩ hinv
  simp only at hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.check_instr_loop2.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      intro h0; obtain ⟨a, b⟩ := hinv h0
      exact ⟨a, fun z hz1 hb => b z (by scalar_tac) hz1 hb⟩
  · intro x' hx'
    simp only [opt.regcheck.check_instr_loop2.body] at hx'
    split at hx'
    · rename_i hlt
      rw [contains_eq, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨e2, he2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨x1, hx1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hx1v := add1_ok _ _ hx1
      refine ⟨fun h0 => ?_, by simp; scalar_tac⟩
      simp only at h0 ⊢
      have step : e1 = 0#u8 ∧ (bmem across x.val = true → ∃ hx : x.val < is_spill.val.length, is_spill.val[x.val] = true) := by
        split at he2
        · rename_i hb
          rw [bind_eq_ok] at he2; obtain ⟨b1, hb1, he2⟩ := he2
          obtain ⟨hbl, hb1'⟩ := sidx_ok _ _ _ hb1
          subst hb1'
          split at he2
          · rename_i hs; simp at he2; subst he2; exact ⟨h0, fun _ => ⟨hbl, hs⟩⟩
          · rw [c_call] at he2; exact absurd h0 (first_err e1 6#u8 (by decide) e2 he2)
        · rename_i hb; simp at he2; subst he2; exact ⟨h0, fun h => by simp_all⟩
      obtain ⟨a, b⟩ := hinv step.1
      refine ⟨a, fun z hz1 hz2 hb => ?_⟩
      rw [hx1v] at hz1
      by_cases e : z = x.val
      · subst e; exact step.2 hb
      · exact b z (by omega) hz2 hb
    · simp at hx'


theorem remove_ok_3 (loc : Slice Std.U32) (live : opt.util.BitSet) (occ : Slice Std.U32) (ds : alloc.vec.Vec ssa.ValId)
    (hll : loc.val.length ≤ U32.max) (live' : opt.util.BitSet) (occ' : Slice Std.U32)
    (h : opt.regcheck.check_instr_loop3 loc live occ ds 0#usize = ok (live', occ')) :
    (∀ j, bmem live' j = (bmem live j && decide (j ∉ dsN ds))) ∧ occ'.val.length = occ.val.length ∧
    (Inv loc.val occ.val live → Inv loc.val occ'.val live') := by
  unfold opt.regcheck.check_instr_loop3 at h
  refine loop_ind _ (fun (z : opt.util.BitSet × Slice Std.U32 × Std.Usize) => ds.val.length - z.2.2.val)
    (fun z => z.2.2.val ≤ ds.val.length ∧
      (∀ j, bmem z.1 j = (bmem live j && decide (j ∉ (dsN ds).take z.2.2.val))) ∧
      z.2.1.val.length = occ.val.length ∧ (Inv loc.val occ.val live → Inv loc.val z.2.1.val z.1))
    (fun (y : opt.util.BitSet × Slice Std.U32) => (∀ j, bmem y.1 j = (bmem live j && decide (j ∉ dsN ds))) ∧
      y.2.val.length = occ.val.length ∧ (Inv loc.val occ.val live → Inv loc.val y.2.val y.1))
    ?_ _ _ ⟨by simp, fun j => by simp, rfl, id⟩ h
  rintro ⟨l1, o1, d⟩ ⟨hd, hmem, hlen, hinv⟩
  simp only at hd hmem hlen hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.check_instr_loop3.body] at hy
    split at hy
    · try simp only [bind_tc_eq] at hy
      rw [bind_eq_ok] at hy; obtain ⟨_, _, hy⟩ := hy
      simp only [lift, bind_ok] at hy
      rw [bind_eq_ok] at hy; obtain ⟨_, _, hy⟩ := hy
      repeat (first | (rw [bind_eq_ok] at hy; obtain ⟨_, _, hy⟩ := hy) | (split at hy) | (simp only [lift, bind_ok] at hy))
      all_goals simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      have : d.val = ds.val.length := by scalar_tac
      refine ⟨fun j => ?_, hlen, hinv⟩
      rw [hmem, this, show ds.val.length = (dsN ds).length by simp [dsN], List.take_length]
  · intro x' hx'
    simp only [opt.regcheck.check_instr_loop3.body] at hx'
    split at hx'
    · rename_i hlt
      have hpl : d.val < ds.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨vi, hvi, hx'⟩ := hx'
      obtain ⟨hvil, hvi'⟩ := vidx_ok _ _ _ hvi
      subst hvi'
      simp only [lift, bind_ok, contains_eq, cast_usize] at hx'
      set dv := ds.val[d.val] with hdv
      have ht : (dsN ds).take (d.val+1) = (dsN ds).take d.val ++ [dv.val] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [dsN] using hpl)]; simp [dsN, hdv]
      have hmem' : ∀ (l2 : opt.util.BitSet), (∀ j, bmem l2 j = (bmem l1 j && decide (j ≠ dv.val))) →
          ∀ j, bmem l2 j = (bmem live j && decide (j ∉ (dsN ds).take (d.val+1))) := by
        intro l2 hl2 j
        rw [hl2, hmem, ht]
        by_cases e1 : j ∈ (dsN ds).take d.val <;> by_cases e2 : j = dv.val <;> simp [e1, e2]
      have hmemsame : bmem l1 dv.val = false → ∀ j, bmem l1 j = (bmem live j && decide (j ∉ (dsN ds).take (d.val+1))) := by
        intro hb j
        rw [hmem, ht]
        by_cases e1 : j ∈ (dsN ds).take d.val <;> by_cases e2 : j = dv.val
        · subst e2; simp [e1]
        · simp [e1, e2]
        · rw [e2] at e1 ⊢; rw [hmem] at hb
          have : bmem live dv.val = false := by
            cases h : bmem live dv.val
            · rfl
            · rw [h] at hb; simp_all
          simp [this]
        · simp [e1, e2]
      split at hx'
      · rename_i hb
        obtain ⟨l2, hl2, hl2v⟩ := clear_spec l1 (UScalar.cast .Usize dv)
        rw [hl2, bind_ok] at hx'
        rw [cast_usize] at hl2v
        rw [bind_eq_ok] at hx'; obtain ⟨i1, hi1, hx'⟩ := hx'
        obtain ⟨hil', hi1e⟩ := sidx_ok _ _ _ hi1
        have hil : dv.val < loc.val.length := by simpa [cast_usize] using hil'
        have hi1e' : i1 = loc.val[dv.val] := by rw [hi1e]; simp [cast_usize]
        clear hi1e hil'
        have hdle : dv.val ≤ U32.max := by omega
        have key : ∀ o2 : Slice Std.U32,
            (∀ l (h1 : l < o1.val.length), o1.val[l].val ≠ U32.max → o1.val[l].val ≠ dv.val →
              ∃ h2 : l < o2.val.length, o2.val[l] = o1.val[l]) →
            (∀ l (h2 : l < o2.val.length), o2.val[l].val ≠ U32.max → ∃ h1 : l < o1.val.length, o2.val[l] = o1.val[l] ∧ o1.val[l].val ≠ dv.val) →
            Inv loc.val o1.val l1 → Inv loc.val o2.val l2 := by
          intro o2 hkeep hsub ⟨I1, I2⟩
          refine ⟨fun l h hne => ?_, fun x l hx hlx => ?_⟩
          · obtain ⟨h1, e, hne1⟩ := hsub l h hne
            rw [e] at hne ⊢
            obtain ⟨a, b⟩ := I1 l h1 hne
            exact ⟨by rw [hl2v, a]; simp [hne1], b⟩
          · rw [hl2v] at hx; simp at hx
            obtain ⟨h1, e⟩ := I2 x l hx.1 hlx
            obtain ⟨h2, e2⟩ := hkeep l h1 (by rw [e]; have := (locOf_lt hlx).1; omega) (by rw [e]; exact hx.2)
            exact ⟨h2, by rw [e2, e]⟩
        have hb' : bmem l1 dv.val = true := by simpa using hb
        split at hx'
        · rename_i hn
          have hn' : i1.val ≠ U32.max := by
            rw [← none_val]; intro e; simp [UScalar.eq_of_val_eq e] at hn
          have hloc : locOf loc.val dv.val = some i1.val := by rw [hi1e']; exact locOf_some hil (by rw [← hi1e']; exact hn')
          try simp only [lift, bind_ok] at hx'
          rw [bind_eq_ok] at hx'; obtain ⟨o, ho, hx'⟩ := hx'
          obtain ⟨hol', hoe⟩ := sidx_ok _ _ _ ho
          have hol : i1.val < o1.val.length := by simpa [cast_usize] using hol'
          have hoe' : o = o1.val[i1.val] := by rw [hoe]; simp [cast_usize]
          clear hoe hol'
          split at hx'
          · rename_i heq
            rw [bind_eq_ok] at hx'; obtain ⟨s5, hs5, hx'⟩ := hx'
            rw [bind_eq_ok] at hx'; obtain ⟨d1, hd1, hx'⟩ := hx'
            simp at hx'; subst hx'
            have hd1v := add1_ok _ _ hd1
            have hs5v : s5.val = o1.val.set i1.val opt.regcheck.LOC_NONE := by
              have := (update_ok _ _ _ _ hs5).2; simpa [cast_usize] using this
            have heqv : o.val = dv.val := by
              have := congrArg UScalar.val heq
              rwa [cast_u32 _ (by rw [cast_usize]; exact hdle), cast_usize] at this
            refine ⟨⟨by simp; omega, by simp only; rw [hd1v]; exact hmem' l2 hl2v, by simp only; rw [hs5v, List.length_set, hlen], fun hi0 => ?_⟩, by simp; omega⟩
            simp only
            apply key s5 _ _ (hinv hi0)
            · intro l h1 hne hne2
              refine ⟨by rw [hs5v, List.length_set]; exact h1, ?_⟩
              have : l ≠ i1.val := fun e => by subst e; rw [← hoe'] at hne2; exact hne2 heqv
              simp only [hs5v]; rw [List.getElem_set_ne (Ne.symm this)]
            · intro l h2 hne
              have h1 : l < o1.val.length := by rw [hs5v, List.length_set] at h2; exact h2
              have hli : l ≠ i1.val := by
                intro e; subst e; simp only [hs5v, List.getElem_set_self] at hne; rw [none_val] at hne; exact hne rfl
              refine ⟨h1, by simp only [hs5v]; rw [List.getElem_set_ne (Ne.symm hli)], fun hdv => ?_⟩
              have := ((hinv hi0).1 l h1 (by rw [hdv]; omega)).2
              rw [hdv, hloc] at this; simp at this; exact hli this.symm
          · rename_i hne
            rw [bind_eq_ok] at hx'; obtain ⟨d1, hd1, hx'⟩ := hx'
            simp at hx'; subst hx'
            have hd1v := add1_ok _ _ hd1
            refine ⟨⟨by simp; omega, by simp only; rw [hd1v]; exact hmem' l2 hl2v, hlen, fun hi0 => ?_⟩, by simp; omega⟩
            exfalso
            obtain ⟨h1, e⟩ := (hinv hi0).2 dv.val _ hb' hloc
            apply hne
            apply UScalar.eq_of_val_eq
            rw [cast_u32 _ (by rw [cast_usize]; exact hdle), cast_usize, hoe', e]
        · rename_i hn
          rw [bind_eq_ok] at hx'; obtain ⟨d1, hd1, hx'⟩ := hx'
          simp at hx'; subst hx'
          have hd1v := add1_ok _ _ hd1
          refine ⟨⟨by simp; omega, by simp only; rw [hd1v]; exact hmem' l2 hl2v, hlen, fun hi0 => ?_⟩, by simp; omega⟩
          simp only
          apply key o1 (fun l h1 _ _ => ⟨h1, rfl⟩) _ (hinv hi0)
          intro l h2 hne
          refine ⟨h2, rfl, fun hdv => ?_⟩
          have := ((hinv hi0).1 l h2 hne).2
          rw [hdv, locOf_none] at this; · simp at this
          rintro ⟨-, h1, h2'⟩; apply h2'; simp at hn; rw [← none_val, ← hi1e']; simpa using hn
      · rename_i hb
        rw [bind_eq_ok] at hx'; obtain ⟨d1, hd1, hx'⟩ := hx'
        simp at hx'; subst hx'
        have hd1v := add1_ok _ _ hd1
        simp at hb
        refine ⟨⟨by simp; omega, by simp only; rw [hd1v]; exact hmemsame hb, hlen, hinv⟩, by simp; omega⟩
    · simp at hx'

theorem remove_ok_5 (loc : Slice Std.U32) (live : opt.util.BitSet) (occ : Slice Std.U32) (ds : alloc.vec.Vec ssa.ValId)
    (hll : loc.val.length ≤ U32.max) (live' : opt.util.BitSet) (occ' : Slice Std.U32)
    (h : opt.regcheck.check_instr_loop5 loc live occ ds 0#usize = ok (live', occ')) :
    (∀ j, bmem live' j = (bmem live j && decide (j ∉ dsN ds))) ∧ occ'.val.length = occ.val.length ∧
    (Inv loc.val occ.val live → Inv loc.val occ'.val live') := by
  unfold opt.regcheck.check_instr_loop5 at h
  refine loop_ind _ (fun (z : opt.util.BitSet × Slice Std.U32 × Std.Usize) => ds.val.length - z.2.2.val)
    (fun z => z.2.2.val ≤ ds.val.length ∧
      (∀ j, bmem z.1 j = (bmem live j && decide (j ∉ (dsN ds).take z.2.2.val))) ∧
      z.2.1.val.length = occ.val.length ∧ (Inv loc.val occ.val live → Inv loc.val z.2.1.val z.1))
    (fun (y : opt.util.BitSet × Slice Std.U32) => (∀ j, bmem y.1 j = (bmem live j && decide (j ∉ dsN ds))) ∧
      y.2.val.length = occ.val.length ∧ (Inv loc.val occ.val live → Inv loc.val y.2.val y.1))
    ?_ _ _ ⟨by simp, fun j => by simp, rfl, id⟩ h
  rintro ⟨l1, o1, d⟩ ⟨hd, hmem, hlen, hinv⟩
  simp only at hd hmem hlen hinv
  constructor
  · intro y hy
    simp only [opt.regcheck.check_instr_loop5.body] at hy
    split at hy
    · try simp only [bind_tc_eq] at hy
      rw [bind_eq_ok] at hy; obtain ⟨_, _, hy⟩ := hy
      simp only [lift, bind_ok] at hy
      rw [bind_eq_ok] at hy; obtain ⟨_, _, hy⟩ := hy
      repeat (first | (rw [bind_eq_ok] at hy; obtain ⟨_, _, hy⟩ := hy) | (split at hy) | (simp only [lift, bind_ok] at hy))
      all_goals simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      have : d.val = ds.val.length := by scalar_tac
      refine ⟨fun j => ?_, hlen, hinv⟩
      rw [hmem, this, show ds.val.length = (dsN ds).length by simp [dsN], List.take_length]
  · intro x' hx'
    simp only [opt.regcheck.check_instr_loop5.body] at hx'
    split at hx'
    · rename_i hlt
      have hpl : d.val < ds.val.length := by scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨vi, hvi, hx'⟩ := hx'
      obtain ⟨hvil, hvi'⟩ := vidx_ok _ _ _ hvi
      subst hvi'
      simp only [lift, bind_ok, contains_eq, cast_usize] at hx'
      set dv := ds.val[d.val] with hdv
      have ht : (dsN ds).take (d.val+1) = (dsN ds).take d.val ++ [dv.val] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [dsN] using hpl)]; simp [dsN, hdv]
      have hmem' : ∀ (l2 : opt.util.BitSet), (∀ j, bmem l2 j = (bmem l1 j && decide (j ≠ dv.val))) →
          ∀ j, bmem l2 j = (bmem live j && decide (j ∉ (dsN ds).take (d.val+1))) := by
        intro l2 hl2 j
        rw [hl2, hmem, ht]
        by_cases e1 : j ∈ (dsN ds).take d.val <;> by_cases e2 : j = dv.val <;> simp [e1, e2]
      have hmemsame : bmem l1 dv.val = false → ∀ j, bmem l1 j = (bmem live j && decide (j ∉ (dsN ds).take (d.val+1))) := by
        intro hb j
        rw [hmem, ht]
        by_cases e1 : j ∈ (dsN ds).take d.val <;> by_cases e2 : j = dv.val
        · subst e2; simp [e1]
        · simp [e1, e2]
        · rw [e2] at e1 ⊢; rw [hmem] at hb
          have : bmem live dv.val = false := by
            cases h : bmem live dv.val
            · rfl
            · rw [h] at hb; simp_all
          simp [this]
        · simp [e1, e2]
      split at hx'
      · rename_i hb
        obtain ⟨l2, hl2, hl2v⟩ := clear_spec l1 (UScalar.cast .Usize dv)
        rw [hl2, bind_ok] at hx'
        rw [cast_usize] at hl2v
        rw [bind_eq_ok] at hx'; obtain ⟨i1, hi1, hx'⟩ := hx'
        obtain ⟨hil', hi1e⟩ := sidx_ok _ _ _ hi1
        have hil : dv.val < loc.val.length := by simpa [cast_usize] using hil'
        have hi1e' : i1 = loc.val[dv.val] := by rw [hi1e]; simp [cast_usize]
        clear hi1e hil'
        have hdle : dv.val ≤ U32.max := by omega
        have key : ∀ o2 : Slice Std.U32,
            (∀ l (h1 : l < o1.val.length), o1.val[l].val ≠ U32.max → o1.val[l].val ≠ dv.val →
              ∃ h2 : l < o2.val.length, o2.val[l] = o1.val[l]) →
            (∀ l (h2 : l < o2.val.length), o2.val[l].val ≠ U32.max → ∃ h1 : l < o1.val.length, o2.val[l] = o1.val[l] ∧ o1.val[l].val ≠ dv.val) →
            Inv loc.val o1.val l1 → Inv loc.val o2.val l2 := by
          intro o2 hkeep hsub ⟨I1, I2⟩
          refine ⟨fun l h hne => ?_, fun x l hx hlx => ?_⟩
          · obtain ⟨h1, e, hne1⟩ := hsub l h hne
            rw [e] at hne ⊢
            obtain ⟨a, b⟩ := I1 l h1 hne
            exact ⟨by rw [hl2v, a]; simp [hne1], b⟩
          · rw [hl2v] at hx; simp at hx
            obtain ⟨h1, e⟩ := I2 x l hx.1 hlx
            obtain ⟨h2, e2⟩ := hkeep l h1 (by rw [e]; have := (locOf_lt hlx).1; omega) (by rw [e]; exact hx.2)
            exact ⟨h2, by rw [e2, e]⟩
        have hb' : bmem l1 dv.val = true := by simpa using hb
        split at hx'
        · rename_i hn
          have hn' : i1.val ≠ U32.max := by
            rw [← none_val]; intro e; simp [UScalar.eq_of_val_eq e] at hn
          have hloc : locOf loc.val dv.val = some i1.val := by rw [hi1e']; exact locOf_some hil (by rw [← hi1e']; exact hn')
          try simp only [lift, bind_ok] at hx'
          rw [bind_eq_ok] at hx'; obtain ⟨o, ho, hx'⟩ := hx'
          obtain ⟨hol', hoe⟩ := sidx_ok _ _ _ ho
          have hol : i1.val < o1.val.length := by simpa [cast_usize] using hol'
          have hoe' : o = o1.val[i1.val] := by rw [hoe]; simp [cast_usize]
          clear hoe hol'
          split at hx'
          · rename_i heq
            rw [bind_eq_ok] at hx'; obtain ⟨s5, hs5, hx'⟩ := hx'
            rw [bind_eq_ok] at hx'; obtain ⟨d1, hd1, hx'⟩ := hx'
            simp at hx'; subst hx'
            have hd1v := add1_ok _ _ hd1
            have hs5v : s5.val = o1.val.set i1.val opt.regcheck.LOC_NONE := by
              have := (update_ok _ _ _ _ hs5).2; simpa [cast_usize] using this
            have heqv : o.val = dv.val := by
              have := congrArg UScalar.val heq
              rwa [cast_u32 _ (by rw [cast_usize]; exact hdle), cast_usize] at this
            refine ⟨⟨by simp; omega, by simp only; rw [hd1v]; exact hmem' l2 hl2v, by simp only; rw [hs5v, List.length_set, hlen], fun hi0 => ?_⟩, by simp; omega⟩
            simp only
            apply key s5 _ _ (hinv hi0)
            · intro l h1 hne hne2
              refine ⟨by rw [hs5v, List.length_set]; exact h1, ?_⟩
              have : l ≠ i1.val := fun e => by subst e; rw [← hoe'] at hne2; exact hne2 heqv
              simp only [hs5v]; rw [List.getElem_set_ne (Ne.symm this)]
            · intro l h2 hne
              have h1 : l < o1.val.length := by rw [hs5v, List.length_set] at h2; exact h2
              have hli : l ≠ i1.val := by
                intro e; subst e; simp only [hs5v, List.getElem_set_self] at hne; rw [none_val] at hne; exact hne rfl
              refine ⟨h1, by simp only [hs5v]; rw [List.getElem_set_ne (Ne.symm hli)], fun hdv => ?_⟩
              have := ((hinv hi0).1 l h1 (by rw [hdv]; omega)).2
              rw [hdv, hloc] at this; simp at this; exact hli this.symm
          · rename_i hne
            rw [bind_eq_ok] at hx'; obtain ⟨d1, hd1, hx'⟩ := hx'
            simp at hx'; subst hx'
            have hd1v := add1_ok _ _ hd1
            refine ⟨⟨by simp; omega, by simp only; rw [hd1v]; exact hmem' l2 hl2v, hlen, fun hi0 => ?_⟩, by simp; omega⟩
            exfalso
            obtain ⟨h1, e⟩ := (hinv hi0).2 dv.val _ hb' hloc
            apply hne
            apply UScalar.eq_of_val_eq
            rw [cast_u32 _ (by rw [cast_usize]; exact hdle), cast_usize, hoe', e]
        · rename_i hn
          rw [bind_eq_ok] at hx'; obtain ⟨d1, hd1, hx'⟩ := hx'
          simp at hx'; subst hx'
          have hd1v := add1_ok _ _ hd1
          refine ⟨⟨by simp; omega, by simp only; rw [hd1v]; exact hmem' l2 hl2v, hlen, fun hi0 => ?_⟩, by simp; omega⟩
          simp only
          apply key o1 (fun l h1 _ _ => ⟨h1, rfl⟩) _ (hinv hi0)
          intro l h2 hne
          refine ⟨h2, rfl, fun hdv => ?_⟩
          have := ((hinv hi0).1 l h2 hne).2
          rw [hdv, locOf_none] at this; · simp at this
          rintro ⟨-, h1, h2'⟩; apply h2'; simp at hn; rw [← none_val, ← hi1e']; simpa using hn
      · rename_i hb
        rw [bind_eq_ok] at hx'; obtain ⟨d1, hd1, hx'⟩ := hx'
        simp at hx'; subst hx'
        have hd1v := add1_ok _ _ hd1
        simp at hb
        refine ⟨⟨by simp; omega, by simp only; rw [hd1v]; exact hmemsame hb, hlen, hinv⟩, by simp; omega⟩
    · simp at hx'


def bsAt (l : List opt.util.BitSet) (t j : Nat) : Bool := if h : t < l.length then bmem l[t] j else false

theorem push_ok {α} (v : alloc.vec.Vec α) (x : α) (w : alloc.vec.Vec α) (h : alloc.vec.Vec.push v x = ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp at h; subst h; simp
  · simp at h

theorem extra_ok_4 (live_in : Slice opt.util.BitSet) (nv : Std.Usize) (t : ssa.BlockId) (extra : alloc.vec.Vec ssa.ValId)
    (hnv : nv.val ≤ U32.max + 1)
    (h : opt.regcheck.check_instr_loop4 live_in nv t (alloc.vec.Vec.new ssa.ValId) 0#usize = ok extra) :
    ∀ j, j ∈ extra.val.map (·.val) ↔ (j < nv.val ∧ bsAt live_in.val t.val j = true) := by
  unfold opt.regcheck.check_instr_loop4 at h
  refine loop_ind _ (fun (z : ssa.BlockId × alloc.vec.Vec ssa.ValId × Std.Usize) => nv.val - z.2.2.val)
    (fun z => z.1 = t ∧ z.2.2.val ≤ nv.val ∧ ∀ j, j ∈ z.2.1.val.map (·.val) ↔ (j < z.2.2.val ∧ bsAt live_in.val t.val j = true))
    (fun (e : alloc.vec.Vec ssa.ValId) => ∀ j, j ∈ e.val.map (·.val) ↔ (j < nv.val ∧ bsAt live_in.val t.val j = true))
    ?_ _ _ ⟨rfl, by simp, fun j => by simp⟩ h
  rintro ⟨t1, ex, x⟩ ⟨ht, hx, hinv⟩
  simp only at ht hx hinv
  subst ht
  constructor
  · intro y hy
    simp only [opt.regcheck.check_instr_loop4.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok, lift] at hy
    · rename_i hge; simp at hy; subst hy
      have : x.val = nv.val := by scalar_tac
      rw [this] at hinv; exact hinv
  · intro x' hx'
    simp only [opt.regcheck.check_instr_loop4.body] at hx'
    split at hx'
    · rename_i hlt
      have hxl : x.val < nv.val := by scalar_tac
      simp only [lift, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨bs, hbs, hx'⟩ := hx'
      obtain ⟨htl, hbs'⟩ := sidx_ok _ _ _ hbs
      rw [cast_usize] at htl
      have hbse : bs = live_in.val[t1.val] := by rw [hbs']; simp [cast_usize]
      clear hbs'
      rw [contains_eq, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨ex2, hex2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨x1, hx1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hx1v := add1_ok _ _ hx1
      have hba : bsAt live_in.val t1.val x.val = bmem bs x.val := by simp [bsAt, htl, hbse]
      refine ⟨⟨rfl, by simp; omega, fun j => ?_⟩, by simp; omega⟩
      simp only
      split at hex2
      · rename_i hb
        have hxvv : (UScalar.cast .U32 x).val = x.val := cast_u32 x (by omega)
        have hw := push_ok _ _ _ hex2
        rw [hw, List.map_append, List.mem_append, hinv, hx1v]
        simp only [List.map_cons, List.map_nil, List.mem_singleton, hxvv]
        have hbt : bsAt live_in.val t1.val x.val = true := by rw [hba]; simpa using hb
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨by omega, h2⟩
          · exact ⟨by omega, hbt⟩
        · rintro ⟨h1, h2⟩
          by_cases e : j = x.val
          · right; exact e
          · left; exact ⟨by omega, h2⟩
      · rename_i hb
        simp at hex2; subst hex2
        rw [hinv, hx1v]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_contra hc
          have : j = x.val := by omega
          subst this; rw [hba] at h2; simp at hb; rw [hb] at h2; simp at h2
    · simp at hx'

theorem extra_ok_6 (live_in : Slice opt.util.BitSet) (nv : Std.Usize) (t : ssa.BlockId) (extra : alloc.vec.Vec ssa.ValId)
    (hnv : nv.val ≤ U32.max + 1)
    (h : opt.regcheck.check_instr_loop6 live_in nv t (alloc.vec.Vec.new ssa.ValId) 0#usize = ok extra) :
    ∀ j, j ∈ extra.val.map (·.val) ↔ (j < nv.val ∧ bsAt live_in.val t.val j = true) := by
  unfold opt.regcheck.check_instr_loop6 at h
  refine loop_ind _ (fun (z : ssa.BlockId × alloc.vec.Vec ssa.ValId × Std.Usize) => nv.val - z.2.2.val)
    (fun z => z.1 = t ∧ z.2.2.val ≤ nv.val ∧ ∀ j, j ∈ z.2.1.val.map (·.val) ↔ (j < z.2.2.val ∧ bsAt live_in.val t.val j = true))
    (fun (e : alloc.vec.Vec ssa.ValId) => ∀ j, j ∈ e.val.map (·.val) ↔ (j < nv.val ∧ bsAt live_in.val t.val j = true))
    ?_ _ _ ⟨rfl, by simp, fun j => by simp⟩ h
  rintro ⟨t1, ex, x⟩ ⟨ht, hx, hinv⟩
  simp only at ht hx hinv
  subst ht
  constructor
  · intro y hy
    simp only [opt.regcheck.check_instr_loop6.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok, lift] at hy
    · rename_i hge; simp at hy; subst hy
      have : x.val = nv.val := by scalar_tac
      rw [this] at hinv; exact hinv
  · intro x' hx'
    simp only [opt.regcheck.check_instr_loop6.body] at hx'
    split at hx'
    · rename_i hlt
      have hxl : x.val < nv.val := by scalar_tac
      simp only [lift, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨bs, hbs, hx'⟩ := hx'
      obtain ⟨htl, hbs'⟩ := sidx_ok _ _ _ hbs
      rw [cast_usize] at htl
      have hbse : bs = live_in.val[t1.val] := by rw [hbs']; simp [cast_usize]
      clear hbs'
      rw [contains_eq, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨ex2, hex2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨x1, hx1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hx1v := add1_ok _ _ hx1
      have hba : bsAt live_in.val t1.val x.val = bmem bs x.val := by simp [bsAt, htl, hbse]
      refine ⟨⟨rfl, by simp; omega, fun j => ?_⟩, by simp; omega⟩
      simp only
      split at hex2
      · rename_i hb
        have hxvv : (UScalar.cast .U32 x).val = x.val := cast_u32 x (by omega)
        have hw := push_ok _ _ _ hex2
        rw [hw, List.map_append, List.mem_append, hinv, hx1v]
        simp only [List.map_cons, List.map_nil, List.mem_singleton, hxvv]
        have hbt : bsAt live_in.val t1.val x.val = true := by rw [hba]; simpa using hb
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨by omega, h2⟩
          · exact ⟨by omega, hbt⟩
        · rintro ⟨h1, h2⟩
          by_cases e : j = x.val
          · right; exact e
          · left; exact ⟨by omega, h2⟩
      · rename_i hb
        simp at hex2; subst hex2
        rw [hinv, hx1v]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_contra hc
          have : j = x.val := by omega
          subst this; rw [hba] at h2; simp at hb; rw [hb] at h2; simp at h2
    · simp at hx'


/-- Values live into the side exit `side` (if any). -/
def sideIn (live_in : List opt.util.BitSet) (side : Option ssa.BlockId) (j : Nat) : Bool :=
  match side with
  | none => false
  | some t => bsAt live_in t.val j

theorem add_live_true (live : opt.util.BitSet) (vs : Slice ssa.ValId) (loc occ : Slice Std.U32)
    (hll : loc.val.length ≤ U32.max) (b : Bool) (live' : opt.util.BitSet) (occ' : Slice Std.U32)
    (h : opt.regcheck.add_live live vs loc occ = ok (b, live', occ')) (e : Std.U8) (code : Std.U8) (hc : code ≠ 0#u8)
    (e' : Std.U8) (he : (if b then ok e else (if e = opt.regcheck.INTERF_OK then ok code else ok e)) = ok e')
    (he' : e' = 0#u8) : e = 0#u8 ∧ b = true := by
  split at he
  · simp at he; subst he; exact ⟨he', by assumption⟩
  · exact absurd he' (first_err e code hc e' he)

@[simp] theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem tail_ok (ins : ssa.SsaInstr) (loc : Slice Std.U32) (live_in : Slice opt.util.BitSet)
    (side : Option ssa.BlockId) (ds : alloc.vec.Vec ssa.ValId) (nv : Nat) (hll : loc.val.length ≤ U32.max)
    (xl : ssa.BlockId → Result (alloc.vec.Vec ssa.ValId))
    (hxl : ∀ t ex, xl t = ok ex → ∀ j, j ∈ ex.val.map (·.val) ↔ (j < nv ∧ bsAt live_in.val t.val j = true))
    (live : opt.util.BitSet) (occ : Slice Std.U32) (e1 : Std.U8) (l1 : opt.util.BitSet) (o1 : Slice Std.U32)
    (hl1 : ∀ j, bmem l1 j = (bmem live j && decide (j ∉ dsN ds))) (ho1 : o1.val.length = occ.val.length)
    (hi1 : Inv loc.val occ.val live → Inv loc.val o1.val l1)
    (e : Std.U8) (live' : opt.util.BitSet) (occ' : Slice Std.U32)
    (h : (do
        let uses ← opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId)
        let s := alloc.vec.Vec.deref uses
        let (b, live2, occ2) ← opt.regcheck.add_live l1 s loc o1
        let (live3, occ3, e2) ←
          if b then ok (live2, occ2, e1)
          else do
            let i ← if e1 = opt.regcheck.INTERF_OK then ok opt.regcheck.INTERF_OPERAND else ok e1
            ok (live2, occ2, i)
        match (generalizing := false) side with
        | none => ok (e2, live3, occ3)
        | some t => do
          let extra ← xl t
          let s1 := alloc.vec.Vec.deref extra
          let (b1, live4, occ4) ← opt.regcheck.add_live live3 s1 loc occ3
          if b1 then ok (e2, live4, occ4)
          else if e2 = opt.regcheck.INTERF_OK then ok (opt.regcheck.INTERF_SIDE, live4, occ4)
          else ok (e2, live4, occ4) : Result (Std.U8 × opt.util.BitSet × Slice Std.U32)) = ok (e, live', occ'))
    (he : e = 0#u8) :
    e1 = 0#u8 ∧ ∃ uses, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
      (∀ j, bmem live' j = ((bmem live j && decide (j ∉ dsN ds)) || decide (j ∈ dsN uses) ||
        (decide (j < nv) && sideIn live_in.val side j))) ∧
      occ'.val.length = occ.val.length ∧ (Inv loc.val occ.val live → Inv loc.val occ'.val live') := by
  rw [bind_eq_ok] at h; obtain ⟨uses, huses, h⟩ := h
  simp only [] at h
  rw [bind_eq_ok] at h; obtain ⟨⟨b, l2, o2⟩, hal, h⟩ := h
  obtain ⟨am, al, ai⟩ := add_live_ok _ _ _ _ hll _ _ _ hal
  simp only [uncurry_apply_pair] at h
  rw [bind_eq_ok] at h; obtain ⟨⟨l3, o3, e2⟩, h3, h⟩ := h
  have h3' : l3 = l2 ∧ o3 = o2 ∧ (if b then ok e1 else (if e1 = opt.regcheck.INTERF_OK then ok opt.regcheck.INTERF_OPERAND else ok e1) : Result Std.U8) = ok e2 := by
    split at h3
    · simp at h3; obtain ⟨rfl, rfl, rfl⟩ := h3; rename_i hb; simp [hb]
    · rename_i hb; rw [bind_eq_ok] at h3; obtain ⟨i, hi, h3⟩ := h3; simp at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      simp [hb]; exact hi
  obtain ⟨rfl, rfl, he2⟩ := h3'
  simp only [uncurry_apply_pair] at h
  have hdsN : ∀ j, j ∈ (alloc.vec.Vec.deref uses).val.map (·.val) ↔ j ∈ dsN uses := by intro j; rw [deref_val]; rfl
  cases side with
  | none =>
    simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨he1, hb⟩ := add_live_true _ _ _ _ hll _ _ _ hal e1 7#u8 (by decide) e2 (by rw [← c_operand]; exact he2) he
    refine ⟨he1, uses, huses, fun j => ?_, by rw [al, ho1], fun hi => ai hb (hi1 hi)⟩
    rw [am, hl1]; simp [sideIn, dsN, Bool.or_assoc]
  | some t =>
    simp only at h
    rw [bind_eq_ok] at h; obtain ⟨ex, hex, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨⟨b1, l4, o4⟩, hal4, h⟩ := h
    obtain ⟨am4, al4, ai4⟩ := add_live_ok _ _ _ _ hll _ _ _ hal4
    simp only [uncurry_apply_pair] at h
    have hres : e = e2 ∧ live' = l4 ∧ occ' = o4 ∧ (b1 = true ∨ e2 ≠ 0#u8) := by
      split at h
      · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, Or.inl (by assumption)⟩
      · split at h
        · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; rw [c_side] at he; simp at he
        · rename_i hne; simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, Or.inr (by rw [c_ok] at hne; exact hne)⟩
    obtain ⟨rfl, rfl, rfl, hb1⟩ := hres
    have hb1' : b1 = true := by rcases hb1 with h | h; exact h; exact absurd he h
    obtain ⟨he1, hb⟩ := add_live_true _ _ _ _ hll _ _ _ hal e1 7#u8 (by decide) e (by rw [← c_operand]; exact he2) he
    refine ⟨he1, uses, huses, fun j => ?_, by rw [al4, al, ho1], fun hi => ai4 hb1' (ai hb (hi1 hi))⟩
    rw [am4, am, hl1]
    have hx := hxl t ex hex j
    have : decide (j ∈ (alloc.vec.Vec.deref ex).val.map (·.val)) = (decide (j < nv) && bsAt live_in.val t.val j) := by
      rw [deref_val]
      by_cases e : j ∈ ex.val.map (·.val)
      · rw [decide_eq_true e]; rw [hx] at e; simp [e.1, e.2]
      · rw [decide_eq_false e]; rw [hx] at e
        by_cases e2 : j < nv
        · simp [e2]; simpa [e2] using e
        · simp [e2]
    rw [this]; simp [sideIn, dsN, Bool.or_assoc]


/-- **One instruction of the backward walk.** -/
theorem check_instr_ok (f : ssa.SsaFunction) (ins : ssa.SsaInstr) (loc : Slice Std.U32) (is_spill : Slice Bool)
    (live_in : Slice opt.util.BitSet) (call : Bool) (live : opt.util.BitSet) (occ : Slice Std.U32)
    (hll : loc.val.length ≤ U32.max) (hnv : f.val_types.val.length ≤ U32.max + 1)
    (e : Std.U8) (live' : opt.util.BitSet) (occ' : Slice Std.U32)
    (h : opt.regcheck.check_instr f ins loc is_spill live_in call live occ = ok (e, live', occ')) (he : e = 0#u8) :
    ∃ side ds uses, opt.ir.instr_side_exit ins = ok side ∧
      opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok ds ∧
      opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
      (∀ d (hd : d < ds.val.length), DefOK ds.val loc.val occ.val live_in.val side d hd) ∧
      (call = true → ∀ x, x < f.val_types.val.length → (bmem live x || sideIn live_in.val side x) = true →
        x ∉ dsN ds → ∃ hx : x < is_spill.val.length, is_spill.val[x] = true) ∧
      (∀ j, bmem live' j = ((bmem live j && decide (j ∉ dsN ds)) || decide (j ∈ dsN uses) ||
        (decide (j < f.val_types.val.length) && sideIn live_in.val side j))) ∧
      occ'.val.length = occ.val.length ∧ (Inv loc.val occ.val live → Inv loc.val occ'.val live') := by
  unfold opt.regcheck.check_instr at h
  dsimp only at h
  rw [bind_eq_ok] at h; obtain ⟨side, hside, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨ds, hds, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨e0, he0, h⟩ := h
  have hnv' : (alloc.vec.Vec.len f.val_types).val ≤ U32.max + 1 := by simpa using hnv
  split at h
  · rename_i hcall
    rw [clone_eq, bind_ok] at h
    rw [bind_eq_ok] at h; obtain ⟨a1, ha1, h⟩ := h
    have ha1v : ∀ j, bmem a1 j = (bmem live j || sideIn live_in.val side j) := by
      cases side with
      | none => simp at ha1; subst ha1; intro j; simp [sideIn]
      | some t =>
        simp only [lift, bind_ok] at ha1
        rw [bind_eq_ok] at ha1; obtain ⟨bs, hbs, ha1⟩ := ha1
        obtain ⟨htl, hbse⟩ := sidx_ok _ _ _ hbs
        rw [cast_usize] at htl
        obtain ⟨ch, s', hu, hus⟩ := union_spec live bs
        rw [hu, bind_ok] at ha1; simp at ha1; subst ha1
        intro j; rw [hus, hbse]; simp [sideIn, bsAt, htl, cast_usize]
    rw [bind_eq_ok] at h; obtain ⟨a2, ha2, h⟩ := h
    have ha2v := clear_loop_ok ds a1 a2 ha2
    rw [bind_eq_ok] at h; obtain ⟨e1, he1, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨⟨l1, o1⟩, hl1, h⟩ := h
    obtain ⟨rm, rl, ri⟩ := remove_ok_3 loc live occ ds hll _ _ hl1
    simp only [uncurry_apply_pair] at h
    obtain ⟨he1', uses, huses, hm, hl, hi⟩ := tail_ok ins loc live_in side ds f.val_types.val.length hll
      (fun t => opt.regcheck.check_instr_loop4 live_in (alloc.vec.Vec.len f.val_types) t (alloc.vec.Vec.new ssa.ValId) 0#usize)
      (fun t ex hex => by simpa using extra_ok_4 live_in _ t ex hnv' hex)
      live occ e1 l1 o1 rm rl ri e live' occ' h he
    obtain ⟨he0', hsp⟩ := spill_loop_ok is_spill _ e0 a2 e1 he1 he1'
    refine ⟨side, ds, uses, hside, hds, huses, defs_loop_ok loc live_in occ side ds e0 he0 he0',
      fun _ x hx hb hnd => ?_, hm, hl, hi⟩
    apply hsp x (by simpa using hx)
    rw [ha2v, ha1v, hb]; simp [hnd]
  · rename_i hcall
    rw [bind_eq_ok] at h; obtain ⟨⟨l1, o1⟩, hl1, h⟩ := h
    obtain ⟨rm, rl, ri⟩ := remove_ok_5 loc live occ ds hll _ _ hl1
    simp only [uncurry_apply_pair] at h
    obtain ⟨he0', uses, huses, hm, hl, hi⟩ := tail_ok ins loc live_in side ds f.val_types.val.length hll
      (fun t => opt.regcheck.check_instr_loop6 live_in (alloc.vec.Vec.len f.val_types) t (alloc.vec.Vec.new ssa.ValId) 0#usize)
      (fun t ex hex => by simpa using extra_ok_6 live_in _ t ex hnv' hex)
      live occ e0 l1 o1 rm rl ri e live' occ' h he
    refine ⟨side, ds, uses, hside, hds, huses, defs_loop_ok loc live_in occ side ds e0 he0 he0',
      fun hc => absurd hc (by simpa using hcall), hm, hl, hi⟩

end BeamcCore.Opt.InterfProofs
