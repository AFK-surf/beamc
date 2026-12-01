/-
Exception-freedom, part 4: `compute_nothrow_from_summaries` seeds (phase 4) and post-fixpoint facts.
-/
import BeamcProofs.Opt.Nothrow.Csr

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.NothrowProofs
open BeamcCore.Opt

/-- Function `i` raises on its own or calls outside the program (a worklist seed). -/
def raises (ss : List mach.NothrowSummary) (n i : Nat) : Bool :=
  !(ss.getD i dflt).local || (cl ss i).any (fun c => decide (n ≤ c))

theorem p4_inner (n : Usize) (cs : alloc.vec.Vec Std.U32) :
    ∀ m (k : Usize) r, cs.val.length - k.val = m → k.val ≤ cs.val.length →
      mach.compute_nothrow_from_summaries_loop3_loop0 n r cs k
        = ok (r || (cs.val.drop k.val).any (fun c => decide (n.val ≤ c.val))) := by
  intro m
  induction m with
  | zero =>
    intro k r hm hk
    unfold mach.compute_nothrow_from_summaries_loop3_loop0; rw [loop.eq_1]
    have : ¬ k < alloc.vec.Vec.len cs := by scalar_tac
    have hd : cs.val.drop k.val = [] := by simp; omega
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop3_loop0.body, iteF this, hd]
    simp
  | succ m ih =>
    intro k r hm hk
    unfold mach.compute_nothrow_from_summaries_loop3_loop0; rw [loop.eq_1]
    have hlt : k.val < cs.val.length := by omega
    obtain ⟨k1, hk1, hk1v⟩ := usucc k (by scalar_tac)
    have hc : k < alloc.vec.Vec.len cs := by scalar_tac
    have hd : cs.val.drop k.val = cs.val[k.val]'hlt :: cs.val.drop k1.val := by
      rw [hk1v]; exact List.drop_eq_getElem_cons hlt
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop3_loop0.body, iteT hc, vidx _ _ hlt]
    simp only [bind_tc_eq, bind_ok, lift]
    have ih' := fun r => ih k1 r (by omega) (by omega)
    unfold mach.compute_nothrow_from_summaries_loop3_loop0 at ih'
    dsimp only at ih'
    rw [hd]
    by_cases hge : UScalar.cast .Usize (cs.val[k.val]'hlt) >= n
    · rw [iteT hge, bind_ok, hk1, bind_ok]
      simp only [bind_ok]
      rw [ih']
      have : n.val ≤ (cs.val[k.val]'hlt).val := by scalar_tac
      simp [this]
    · rw [iteF hge, bind_ok, hk1, bind_ok]
      simp only [bind_ok]
      rw [ih']
      have : ¬ n.val ≤ (cs.val[k.val]'hlt).val := by scalar_tac
      simp [this]

/-- Phase 4 invariant after rows `< i`. -/
def P4 (ss : List mach.NothrowSummary) (n i : Nat) (nt : alloc.vec.Vec Bool) (work : alloc.vec.Vec Std.U32) : Prop :=
  nt.val.length = n ∧
  (∀ j < n, nt.val.getD j false = !(decide (j < i) && raises ss n j)) ∧
  work.val.map (·.val) = (List.range i).filter (raises ss n)

theorem p4_outer (sums : Slice mach.NothrowSummary) (n : Usize) (hn : n.val = sums.val.length)
    (hsmall : n.val < U32.max) :
    ∀ m (i : Usize) nt work, n.val - i.val = m → i.val ≤ n.val → P4 sums.val n.val i.val nt work →
      ∃ nt' work', mach.compute_nothrow_from_summaries_loop3 sums n i nt work = ok (nt', work') ∧
        P4 sums.val n.val n.val nt' work' := by
  intro m
  induction m with
  | zero =>
    intro i nt work hm hi hP
    have e : i.val = n.val := by omega
    rw [e] at hP
    refine ⟨nt, work, ?_, hP⟩
    unfold mach.compute_nothrow_from_summaries_loop3; rw [loop.eq_1]
    have : ¬ i < n := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop3.body, iteF this]
    simp
  | succ m ih =>
    intro i nt work hm hi hP
    obtain ⟨h1, h2, h3⟩ := hP
    unfold mach.compute_nothrow_from_summaries_loop3; rw [loop.eq_1]
    have hlt : i.val < n.val := by omega
    obtain ⟨i1, hi1, hi1v⟩ := usucc i (by scalar_tac)
    have hc : i < n := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop3.body, iteT hc, sidx _ _ (by omega)]
    simp only [bind_tc_eq, bind_ok]
    rw [p4_inner n _ _ 0#usize _ rfl (by simp), bind_ok]
    have ih' := fun nt work => ih i1 nt work (by omega) (by omega)
    unfold mach.compute_nothrow_from_summaries_loop3 at ih'
    dsimp only at ih'
    have hr : raises sums.val n.val i.val =
        (decide ¬ (sums.val[i.val]'(by omega)).local = true ||
          ((sums.val[i.val]'(by omega)).callees.val.drop (0#usize : Usize).val).any (fun c => decide (n.val ≤ c.val))) := by
      simp [raises, cl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i.val < sums.val.length by omega),
        List.any_map, Function.comp_def]
    have hwl : work.val.length ≤ i.val := by
      have := congrArg List.length h3; simp at this; have := List.length_filter_le (raises sums.val n.val) (List.range i.val); simp at this; omega
    rw [← hr]
    by_cases hrs : raises sums.val n.val i.val = true
    · rw [iteT hrs, vidx_mut _ _ (by omega), bind_ok]
      simp only [uncurry_apply_pair, lift, bind_ok]
      have hum : U32.max ≤ Usize.max := by scalar_tac
      obtain ⟨w2, hw2, hw2v⟩ := (spec_iff_ok _ _).1 (alloc.vec.Vec.push_spec work (UScalar.cast .U32 i) (by
        omega))
      rw [hw2, bind_ok]
      simp only [bind_ok, hi1, uncurry_apply_pair]
      have hci : (UScalar.cast .U32 i).val = i.val := cast_val _ _ (by simp; omega)
      obtain ⟨nt', work', e1, e2⟩ := ih' (alloc.vec.Vec.set nt i false) w2 (by
        refine ⟨by simp [alloc.vec.Vec.set_val_eq, h1], ?_, ?_⟩
        · intro j hj
          simp only [alloc.vec.Vec.set_val_eq]
          by_cases e : j = i.val
          · subst e; rw [getD_set_self, hi1v]; simp [hrs]
          · rw [getD_set_ne _ _ _ e, h2 j hj, hi1v]
            by_cases e2 : j < i.val
            · simp [e2, show j < i.val + 1 by omega]
            · simp [e2, show ¬ j < i.val + 1 by omega]
        · rw [hw2v, List.map_append, h3, hi1v, List.range_succ, List.filter_append]
          simp [hrs, hci])
      exact ⟨nt', work', e1, e2⟩
    · rw [iteF hrs]
      simp only [bind_ok, hi1, uncurry_apply_pair]
      obtain ⟨nt', work', e1, e2⟩ := ih' nt work (by
        refine ⟨h1, ?_, ?_⟩
        · intro j hj
          rw [h2 j hj, hi1v]
          by_cases e : j = i.val
          · subst e; simp [hrs]
          · by_cases e2 : j < i.val
            · simp [e2, show j < i.val + 1 by omega]
            · simp [e2, show ¬ j < i.val + 1 by omega]
        · rw [h3, hi1v, List.range_succ, List.filter_append]
          simp [hrs])
      exact ⟨nt', work', e1, e2⟩

theorem count_set_true (l : List Bool) (i : Nat) (h : l.getD i false = true) :
    (l.set i false).count true + 1 = l.count true := by
  have hi : i < l.length := by
    by_contra hc; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ i)] at h
  have hl : l[i] = true := by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp at hl; subst hl; simp [List.count_cons]
    | succ k =>
      simp only [List.set_cons_succ, List.count_cons]
      have := ih k (by simpa using h) (by simpa using hi) (by simpa using hl)
      omega

theorem mem_cl (ss : List mach.NothrowSummary) (g f : Nat) :
    f ∈ cl ss g ↔ ∃ c ∈ (ss.getD g dflt).callees.val, c.val = f := by
  simp [cl]

theorem postfix_caller (ss : List mach.NothrowSummary) (S : List Bool) (hS : Postfix ss S) (g f : Nat)
    (hg : g < ss.length) (hf : f ∈ cl ss g) (hSf : S.getD f false = false) : S.getD g false = false := by
  cases h : S.getD g false
  · rfl
  · have := hS.2 g hg h
    simp only [fnOK, Bool.and_eq_true, List.all_eq_true] at this
    obtain ⟨c, hc, rfl⟩ := (mem_cl ss g f).1 hf
    have := this.2 c hc
    simp only [cgood, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [hSf] at this; exact absurd this.2 (by simp)

theorem postfix_raises (ss : List mach.NothrowSummary) (S : List Bool) (hS : Postfix ss S) (i : Nat)
    (hi : i < ss.length) (hr : raises ss ss.length i = true) : S.getD i false = false := by
  cases h : S.getD i false
  · rfl
  · have := hS.2 i hi h
    simp only [fnOK, Bool.and_eq_true, List.all_eq_true] at this
    simp only [raises, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq] at hr
    rcases hr with hr | ⟨c, hc, hcn⟩
    · rw [this.1] at hr; simp at hr
    · obtain ⟨c', hc', rfl⟩ := (mem_cl ss i c).1 hc
      have := this.2 c' hc'
      simp [cgood] at this; omega

end BeamcCore.Opt.NothrowProofs
