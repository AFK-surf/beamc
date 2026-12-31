import BeamcProofs.Opt.Extracted.SroaSubstReads
/-
  Substituting uses rewrites exactly the reads of a terminator.

  `term_subst_uses_reads` follows the production `term_subst_uses` and
  `term_uses`, as `instr_subst_uses_reads` does for instructions. The proof
  follows the BSM version in `BsmFuncWfChain`, keeping only the reads.
-/

namespace BeamcProofs.Opt.Extracted.Sroa.SubstReads

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok add1_ok vidx_ok)

theorem term_subst_cases_preserves {cases_ cases' : alloc.vec.Vec ssa.SwitchCase}
    {table : Slice ssa.ValId} {k : Usize}
    (hrun : opt.ir.term_subst_uses_loop table cases_ k = ok cases') :
    cases'.val.length = cases_.val.length ∧
    ∀ j, k.val ≤ j → j < cases_.val.length →
      ∀ sc sc', cases_.val[j]? = some sc → cases'.val[j]? = some sc' →
        sc'.target = sc.target ∧ sc'.args.val = sc.args.val.map (fun u => table.val[u.val]?.getD u) := by
  unfold opt.ir.term_subst_uses_loop at hrun
  refine loop_partial _
    (fun st : alloc.vec.Vec ssa.SwitchCase × Usize =>
      st.1.val.length = cases_.val.length ∧
      (∀ j, st.2.val ≤ j → j < cases_.val.length → st.1.val[j]? = cases_.val[j]?) ∧
      (∀ j, k.val ≤ j → j < st.2.val →
        ∀ sc sc', cases_.val[j]? = some sc → st.1.val[j]? = some sc' →
          sc'.target = sc.target ∧ sc'.args.val = sc.args.val.map (fun u => table.val[u.val]?.getD u)))
    (fun res =>
      res.val.length = cases_.val.length ∧
      ∀ j, k.val ≤ j → j < cases_.val.length →
        ∀ sc sc', cases_.val[j]? = some sc → res.val[j]? = some sc' →
          sc'.target = sc.target ∧ sc'.args.val = sc.args.val.map (fun u => table.val[u.val]?.getD u))
    ?_ (cases_, k) ⟨rfl, fun _ _ _ => rfl, fun _ h1 h2 => by dsimp only at h2; omega⟩ cases' hrun
  rintro ⟨cur, i⟩ ⟨hlen, hafter, hbefore⟩
  dsimp only at hlen hafter hbefore
  constructor
  · intro res hstop
    simp only [opt.ir.term_subst_uses_loop.body] at hstop
    split at hstop
    · simp [bind_eq_ok] at hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hge' : cases_.val.length ≤ i.val := by rw [← hlen]; scalar_tac
      exact ⟨hlen, fun j h1 h2 => hbefore j h1 (Nat.lt_of_lt_of_le h2 hge')⟩
  · rintro ⟨cur', i'⟩ hstep
    simp only [opt.ir.term_subst_uses_loop.body, lift, bind_ok] at hstep
    split at hstep
    · rename_i hlt
      obtain ⟨⟨sc, back⟩, hmut, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨s1, hs1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨i1, hi1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      have hiEq := add1_ok _ _ hi1
      obtain ⟨hread, hback⟩ := Specret.open_row hmut
      have hiLt : i.val < cases_.val.length := by rw [← hlen]; scalar_tac
      have hscAt : cases_.val[i.val]? = some sc := (hafter i.val (Nat.le_refl _) hiLt).symm.trans hread
      have hbackVal : (back { sc with args := { slice := s1 } }).val =
          cur.val.set i.val { sc with args := { slice := s1 } } := by
        have h1 := congrArg (fun v : alloc.vec.Vec ssa.SwitchCase => v.val)
          (congrFun hback { sc with args := { slice := s1 } })
        simpa [alloc.vec.Vec.set_val_eq] using h1
      have hargsMap : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val =
          sc.args.val.map (fun u => table.val[u.val]?.getD u) := r_all_val hs1
      dsimp only
      refine ⟨by rw [hbackVal, List.length_set, hlen], fun j hj1 hj2 => ?_,
        fun j hj1 hj2 sc0 sc' hsc0 hsc' => ?_⟩
      · rw [hbackVal, List.getElem?_set_ne (by omega)]
        exact hafter j (by omega) hj2
      · rw [hbackVal] at hsc'
        by_cases hji : j = i.val
        · subst hji
          rw [List.getElem?_set_self (by omega), Option.some.injEq] at hsc'
          have hscEq : sc = sc0 := Option.some.inj (hscAt.symm.trans hsc0)
          subst hscEq; subst hsc'
          exact ⟨rfl, hargsMap⟩
        · rw [List.getElem?_set_ne (Ne.symm hji)] at hsc'
          exact hbefore j hj1 (by omega) sc0 sc' hsc0 hsc'
    · cases Result.ok_injective hstep

private theorem term_uses_loop_map {cases1 cases2 : alloc.vec.Vec ssa.SwitchCase}
    {b1 b2 a1 : alloc.vec.Vec ssa.ValId} {f : ssa.ValId → ssa.ValId}
    (hlen : cases2.val.length = cases1.val.length)
    (hcases : ∀ j, j < cases1.val.length → ∀ sc1 sc2,
      cases1.val[j]? = some sc1 → cases2.val[j]? = some sc2 →
      sc2.args.val = sc1.args.val.map f)
    (hb : b2.val = b1.val.map f)
    (h1 : opt.ir.term_uses_loop cases1 b1 0#usize = ok a1) :
    ∃ a2, opt.ir.term_uses_loop cases2 b2 0#usize = ok a2 ∧ a2.val = a1.val.map f := by
  have hgen : ∀ (n : Nat) (k : Usize) (c1 c2 : alloc.vec.Vec ssa.ValId),
      cases1.val.length - k.val = n →
      k.val ≤ cases1.val.length →
      c2.val = c1.val.map f →
      opt.ir.term_uses_loop cases1 c1 k = ok a1 →
      ∃ a2, opt.ir.term_uses_loop cases2 c2 k = ok a2 ∧ a2.val = a1.val.map f := by
    intro n
    induction n with
    | zero =>
      intro k c1 c2 hn hkle hc hloop
      have hge : cases1.val.length ≤ k.val := by omega
      unfold opt.ir.term_uses_loop at hloop
      rw [loop] at hloop
      simp only [opt.ir.term_uses_loop.body] at hloop
      have hnotLt1 : ¬ (k < cases1.len) := by
        intro h; have : k.val < cases1.val.length := by scalar_tac
        omega
      simp only [hnotLt1, ↓reduceIte, bind_ok] at hloop
      cases Result.ok_injective hloop
      refine ⟨c2, ?_, hc⟩
      unfold opt.ir.term_uses_loop
      rw [loop]
      simp only [opt.ir.term_uses_loop.body]
      have hnotLt2 : ¬ (k < cases2.len) := by
        intro h; have : k.val < cases2.val.length := by scalar_tac
        omega
      simp [hnotLt2]
    | succ m ih =>
      intro k c1 c2 hn hkle hc hloop
      have hkLt1 : k.val < cases1.val.length := by omega
      have hkLt2 : k.val < cases2.val.length := by omega
      unfold opt.ir.term_uses_loop at hloop
      rw [loop] at hloop
      simp only [opt.ir.term_uses_loop.body] at hloop
      have hlt1 : k < cases1.len := by scalar_tac
      simp only [hlt1, ↓reduceIte] at hloop
      obtain ⟨r, hr, hloop⟩ := (bind_eq_ok _ _ _).mp hloop
      obtain ⟨sc1, hsc1, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hsc1
      obtain ⟨c1', hc1', hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨k1, hk1, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases Result.ok_injective hr
      have hk1Val := add1_ok _ _ hk1
      have hscMap := hcases k.val hkLt1 _ _ (List.getElem?_eq_getElem hkLt1) (List.getElem?_eq_getElem hkLt2)
      obtain ⟨c2', hc2', hc2'Val⟩ := push_all_of_len (s2 := (cases2.val[k.val]'hkLt2).args.deref) (b2 := c2)
        (by simp [BeamcProofs.Ssa.deref_val, hscMap]) (by rw [hc, List.length_map]) hc1'
      have hc'Map : c2'.val = c1'.val.map f := by
        rw [hc2'Val, FactOperands.append_uses hc1', List.map_append, hc]
        simp [BeamcProofs.Ssa.deref_val, hscMap]
      obtain ⟨a2, ha2, ha2Val⟩ := ih k1 c1' c2' (by omega) (by omega) hc'Map hloop
      refine ⟨a2, ?_, ha2Val⟩
      unfold opt.ir.term_uses_loop
      rw [loop]
      simp only [opt.ir.term_uses_loop.body]
      have hlt2 : k < cases2.len := by scalar_tac
      have hidx2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SwitchCase) cases2 k =
          ok (cases2.val[k.val]'hkLt2) := by
        obtain ⟨v, hv, hvEq⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
          (alloc.vec.Vec.index_usize_spec cases2 k (by scalar_tac))
        exact hvEq ▸ hv
      simp only [hlt2, ↓reduceIte, hidx2, bind_ok, hc2', hk1]
      exact ha2
  exact hgen cases1.val.length 0#usize b1 b2 (by simp) (Nat.zero_le _) hb h1

/-- **Substituting uses rewrites exactly the reads of a terminator.** -/
theorem term_subst_uses_reads {tm tm' : ssa.SsaTerm} {table : Slice ssa.ValId}
    (hsub : opt.ir.term_subst_uses tm table = ok tm') :
    ∀ us, opt.ir.term_uses tm (alloc.vec.Vec.new ssa.ValId) = ok us →
      ∃ us', opt.ir.term_uses tm' (alloc.vec.Vec.new ssa.ValId) = ok us' ∧
        us'.val = us.val.map (fun u => table.val[u.val]?.getD u) := by
  let f : ssa.ValId → ssa.ValId := fun u => table.val[u.val]?.getD u
  have hr : ∀ x y, opt.ir.r x table = ok y → y = f x := fun x y h =>
    Result.ok_injective (h.symm.trans (RewriteSubst.lookup table x))
  cases tm with
  | Return v | TailCallDirect _ v | TailCallBif _ _ v =>
    simp only [opt.ir.term_subst_uses, lift, bind_ok] at hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hv : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = v.val.map f := r_all_val hs1
    intro us hu
    obtain ⟨us', hu', hu'Val⟩ := push_all_of_len (s2 := ({ slice := s1 } : alloc.vec.Vec ssa.ValId).deref)
      (b2 := alloc.vec.Vec.new ssa.ValId) (by simp [BeamcProofs.Ssa.deref_val, hv]) rfl hu
    exact ⟨us', hu', by rw [hu'Val, FactOperands.append_uses hu]; simp [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.new, hv, f]⟩
  | Jump dst args =>
    simp only [opt.ir.term_subst_uses, lift, bind_ok] at hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hargs : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = args.val.map f := r_all_val hs1
    intro us hu
    obtain ⟨us', hu', hu'Val⟩ := push_all_of_len (s2 := ({ slice := s1 } : alloc.vec.Vec ssa.ValId).deref)
      (b2 := alloc.vec.Vec.new ssa.ValId) (by simp [BeamcProofs.Ssa.deref_val, hargs]) rfl hu
    exact ⟨us', hu', by rw [hu'Val, FactOperands.append_uses hu]; simp [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.new, hargs, f]⟩
  | Branch cond tb ta eb ea =>
    simp only [opt.ir.term_subst_uses, lift, bind_ok] at hsub
    obtain ⟨c', hc', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨s2, hs2, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hta : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = ta.val.map f := r_all_val hs1
    have hea : ({ slice := s2 } : alloc.vec.Vec ssa.ValId).val = ea.val.map f := r_all_val hs2
    intro us hu
    simp only [opt.ir.term_uses] at hu ⊢
    obtain ⟨o1, ho1, hu⟩ := (bind_eq_ok _ _ _).mp hu
    obtain ⟨o2, ho2, hu⟩ := (bind_eq_ok _ _ _).mp hu
    obtain ⟨o1', ho1', ho1'Val⟩ := vec_push_of_len (x2 := c') rfl ho1
    obtain ⟨o2', ho2', ho2'Val⟩ := push_all_of_len (s2 := ({ slice := s1 } : alloc.vec.Vec ssa.ValId).deref)
      (b2 := o1') (by simp [BeamcProofs.Ssa.deref_val, hta])
      (by rw [ho1'Val, push_ok _ _ _ ho1]; simp) ho2
    obtain ⟨us', hu', hu'Val⟩ := push_all_of_len (s2 := ({ slice := s2 } : alloc.vec.Vec ssa.ValId).deref)
      (b2 := o2') (by simp [BeamcProofs.Ssa.deref_val, hea])
      (by rw [ho2'Val, FactOperands.append_uses ho2, ho1'Val, push_ok _ _ _ ho1]; simp [BeamcProofs.Ssa.deref_val, hta]) hu
    refine ⟨us', by simp [ho1', ho2', hu'], ?_⟩
    rw [hu'Val, ho2'Val, ho1'Val, FactOperands.append_uses hu, FactOperands.append_uses ho2,
      push_ok _ _ _ ho1, hr cond c' hc']
    simp [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.new, hta, hea, f]
  | Raise k r =>
    simp only [opt.ir.term_subst_uses] at hsub
    obtain ⟨r', hr', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    intro us hu
    obtain ⟨us', hu', hu'Val⟩ := vec_push_of_len (x2 := r') rfl hu
    exact ⟨us', hu', by rw [hu'Val, push_ok _ _ _ hu, hr r r' hr']; simp [alloc.vec.Vec.new, f]⟩
  | Unreachable =>
    simp only [opt.ir.term_subst_uses] at hsub
    cases Result.ok_injective hsub
    intro us hu
    simp only [opt.ir.term_uses] at hu ⊢
    cases Result.ok_injective hu
    exact ⟨_, rfl, by simp [alloc.vec.Vec.new]⟩
  | Switch val kind cases_ defBb defArgs =>
    simp only [opt.ir.term_subst_uses, lift, bind_ok] at hsub
    obtain ⟨v', hv', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨cases', hcases', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    obtain ⟨hclen, hcMap⟩ := term_subst_cases_preserves hcases'
    have hdef : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = defArgs.val.map f := r_all_val hs1
    intro us hu
    simp only [opt.ir.term_uses] at hu ⊢
    obtain ⟨o1, ho1, hu⟩ := (bind_eq_ok _ _ _).mp hu
    obtain ⟨o2, ho2, hu⟩ := (bind_eq_ok _ _ _).mp hu
    obtain ⟨o1', ho1', ho1'Val⟩ := vec_push_of_len (x2 := v') rfl ho1
    have ho1Map : o1'.val = o1.val.map f := by
      rw [ho1'Val, push_ok _ _ _ ho1, hr val v' hv']; simp [alloc.vec.Vec.new, f]
    obtain ⟨o2', ho2', ho2'Map⟩ := term_uses_loop_map hclen
      (fun j hj sc1 sc2 h1 h2 => (hcMap j (Nat.zero_le _) hj sc1 sc2 h1 h2).2) ho1Map ho2
    obtain ⟨us', hu', hu'Val⟩ := push_all_of_len (s2 := ({ slice := s1 } : alloc.vec.Vec ssa.ValId).deref)
      (b2 := o2') (by simp [BeamcProofs.Ssa.deref_val, hdef, f]) (by rw [ho2'Map, List.length_map]) hu
    refine ⟨us', by simp [ho1', ho2', hu'], ?_⟩
    rw [hu'Val, FactOperands.append_uses hu, List.map_append, ho2'Map]
    simp [BeamcProofs.Ssa.deref_val, hdef, f]
  | TailCallApply m fn args =>
    simp only [opt.ir.term_subst_uses, lift, bind_ok] at hsub
    obtain ⟨m', hm', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨fn', hfn', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hargs : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = args.val.map f := r_all_val hs1
    intro us hu
    simp only [opt.ir.term_uses] at hu ⊢
    obtain ⟨o1, ho1, hu⟩ := (bind_eq_ok _ _ _).mp hu
    obtain ⟨o2, ho2, hu⟩ := (bind_eq_ok _ _ _).mp hu
    obtain ⟨o1', ho1', ho1'Val⟩ := vec_push_of_len (x2 := m') rfl ho1
    obtain ⟨o2', ho2', ho2'Val⟩ := vec_push_of_len (x2 := fn')
      (by rw [ho1'Val, push_ok _ _ _ ho1]; simp) ho2
    obtain ⟨us', hu', hu'Val⟩ := push_all_of_len (s2 := ({ slice := s1 } : alloc.vec.Vec ssa.ValId).deref)
      (b2 := o2') (by simp [BeamcProofs.Ssa.deref_val, hargs])
      (by rw [ho2'Val, ho1'Val, push_ok _ _ _ ho2, push_ok _ _ _ ho1]; simp) hu
    refine ⟨us', by simp [ho1', ho2', hu'], ?_⟩
    rw [hu'Val, ho2'Val, ho1'Val, FactOperands.append_uses hu, push_ok _ _ _ ho2, push_ok _ _ _ ho1,
      hr m m' hm', hr fn fn' hfn']
    simp [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.new, hargs, f]
  | TailCallFun fn args =>
    simp only [opt.ir.term_subst_uses, lift, bind_ok] at hsub
    obtain ⟨fn', hfn', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hargs : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = args.val.map f := r_all_val hs1
    intro us hu
    simp only [opt.ir.term_uses] at hu ⊢
    obtain ⟨o1, ho1, hu⟩ := (bind_eq_ok _ _ _).mp hu
    obtain ⟨o1', ho1', ho1'Val⟩ := vec_push_of_len (x2 := fn') rfl ho1
    obtain ⟨us', hu', hu'Val⟩ := push_all_of_len (s2 := ({ slice := s1 } : alloc.vec.Vec ssa.ValId).deref)
      (b2 := o1') (by simp [BeamcProofs.Ssa.deref_val, hargs])
      (by rw [ho1'Val, push_ok _ _ _ ho1]; simp) hu
    refine ⟨us', by simp [ho1', hu'], ?_⟩
    rw [hu'Val, ho1'Val, FactOperands.append_uses hu, push_ok _ _ _ ho1, hr fn fn' hfn']
    simp [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.new, hargs, f]

end BeamcProofs.Opt.Extracted.Sroa.SubstReads
