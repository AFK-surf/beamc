import BeamcProofs.Opt.Extracted.SroaPlanLowering
import BeamcProofs.Opt.Extracted.FactOperands
/-
  Substituting uses rewrites exactly the reads of an instruction.

  `instr_subst_uses_reads` follows the production `instr_subst_uses` and
  `instr_uses`: the reads of the rewritten instruction are the reads of the
  original through the table. The proof follows the BSM version in
  `BsmFuncWfChain`, keeping only the reads.
-/

namespace BeamcProofs.Opt.Extracted.Sroa.SubstReads

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)

theorem vec_push_of_lt {α : Type} (v : alloc.vec.Vec α) (x : α)
    (hlt : v.val.length < Usize.max) :
    ∃ out, alloc.vec.Vec.push v x = ok out ∧ out.val = v.val ++ [x] := by
  obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1 (alloc.vec.Vec.push_spec v x (by scalar_tac))
  exact ⟨out, hout, hval⟩

theorem vec_push_of_len {α : Type} {v1 v2 out1 : alloc.vec.Vec α} {x1 x2 : α}
    (hlen : v2.val.length = v1.val.length)
    (h1 : alloc.vec.Vec.push v1 x1 = ok out1) :
    ∃ out2, alloc.vec.Vec.push v2 x2 = ok out2 ∧ out2.val = v2.val ++ [x2] := by
  have hle : out1.val.length ≤ Usize.max := out1.property
  rw [push_ok _ _ _ h1, List.length_append, List.length_singleton] at hle
  exact vec_push_of_lt v2 x2 (by omega)

theorem push_all_of_len {s1 s2 : Slice ssa.ValId} {b1 b2 a1 : alloc.vec.Vec ssa.ValId}
    (hsLen : s2.val.length = s1.val.length) (hbLen : b2.val.length = b1.val.length)
    (h1 : opt.ir.push_all s1 b1 = ok a1) :
    ∃ a2, opt.ir.push_all s2 b2 = ok a2 ∧ a2.val = b2.val ++ s2.val := by
  have ha1Eq := FactOperands.append_uses h1
  have hmax : b1.val.length + s1.val.length ≤ Usize.max := by
    have := a1.property
    rw [ha1Eq, List.length_append] at this
    exact this
  have hloop : ∀ (n : Nat) (k : Usize) (cur : alloc.vec.Vec ssa.ValId),
      s2.val.length - k.val = n →
      k.val ≤ s2.val.length →
      cur.val.length + (s2.val.length - k.val) ≤ Usize.max →
      ∃ out, opt.ir.push_all_loop s2 cur k = ok out ∧ out.val = cur.val ++ s2.val.drop k.val := by
    intro n
    induction n with
    | zero =>
      intro k cur hn hkle _
      have hge : s2.val.length ≤ k.val := by omega
      refine ⟨cur, ?_, by simp [List.drop_eq_nil_of_le hge]⟩
      unfold opt.ir.push_all_loop
      rw [loop]
      simp only [opt.ir.push_all_loop.body]
      have hnotLt : ¬ (k < s2.len) := by
        intro h; have : k.val < s2.val.length := by scalar_tac
        omega
      simp [hnotLt]
    | succ m ih =>
      intro k cur hn hkle hbound
      have hkLt : k.val < s2.val.length := by omega
      have hpushLt : cur.val.length < Usize.max := by omega
      have hk1Le : k.val + 1 ≤ Usize.max := by
        have := s2.property; omega
      obtain ⟨cur1, hcur1, hcur1Val⟩ := vec_push_of_lt cur (s2.val[k.val]'hkLt) hpushLt
      have hk1Ex : ∃ k1 : Usize, k + 1#usize = ok k1 ∧ k1.val = k.val + 1 := by
        obtain ⟨k1, hk1, hk1v⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1 (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        exact ⟨k1, hk1, by simpa using hk1v⟩
      obtain ⟨k1, hk1, hk1Val⟩ := hk1Ex
      have hidx : Slice.index_usize s2 k = ok (s2.val[k.val]'hkLt) := by
        simp [Slice.index_usize, hkLt]
      obtain ⟨out, hout, houtVal⟩ := ih k1 cur1 (by omega) (by omega)
        (by rw [hcur1Val, List.length_append, List.length_singleton]; omega)
      refine ⟨out, ?_, ?_⟩
      · unfold opt.ir.push_all_loop
        rw [loop]
        simp only [opt.ir.push_all_loop.body]
        have hltU : k < s2.len := by scalar_tac
        simp only [hltU, ↓reduceIte, hidx, bind_ok, hcur1, hk1]
        exact hout
      · rw [houtVal, hcur1Val, hk1Val, List.append_assoc, List.singleton_append,
          ← List.drop_eq_getElem_cons hkLt]
  simpa using hloop s2.val.length 0#usize b2 (by simp) (Nat.zero_le _) (by simp; omega)

theorem r_all_val {s s1 : Slice ssa.ValId} {table : Slice ssa.ValId}
    (hrun : opt.ir.r_all s table = ok s1) :
    s1.val = s.val.map (fun id => table.val[id.val]?.getD id) := by
  have := RewriteSubst.operand_rows hrun
  exact this

theorem instr_subst_uses_reads {ins ins' : ssa.SsaInstr} {table : Slice ssa.ValId}
    (hsub : opt.ir.instr_subst_uses ins table = ok ins') :
    ∀ us, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us →
      ∃ us', opt.ir.instr_uses ins' (alloc.vec.Vec.new ssa.ValId) = ok us' ∧
        us'.val = us.val.map (fun u => table.val[u.val]?.getD u) := by
  let f : ssa.ValId → ssa.ValId := fun u => table.val[u.val]?.getD u
  have hr : ∀ x y, opt.ir.r x table = ok y → y = f x := fun x y h =>
    Result.ok_injective (h.symm.trans (RewriteSubst.lookup table x))
  have h1use : ∀ (x x' : ssa.ValId) (us : alloc.vec.Vec ssa.ValId),
      x' = f x →
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) x = ok us →
      ∃ us', alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) x' = ok us' ∧ us'.val = us.val.map f := by
    intro x x' us hx hu
    obtain ⟨us', hu', hu'Val⟩ := vec_push_of_len (x2 := x') rfl hu
    exact ⟨us', hu', by rw [hu'Val, push_ok _ _ _ hu, hx]; simp [alloc.vec.Vec.new, f]⟩
  have h2use : ∀ (x y x' y' : ssa.ValId) (us : alloc.vec.Vec ssa.ValId),
      x' = f x → y' = f y →
      (do let o1 ← alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) x; alloc.vec.Vec.push o1 y) = ok us →
      ∃ us', (do let o1 ← alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) x'; alloc.vec.Vec.push o1 y') = ok us' ∧
        us'.val = us.val.map f := by
    intro x y x' y' us hx hy hu
    obtain ⟨o1, ho1, ho2⟩ := (bind_eq_ok _ _ _).mp hu
    obtain ⟨o1', ho1', ho1'Val⟩ := vec_push_of_len (x2 := x') rfl ho1
    obtain ⟨us', hu', hu'Val⟩ := vec_push_of_len (x2 := y')
      (by rw [ho1'Val, push_ok _ _ _ ho1]; simp) ho2
    exact ⟨us', by simp [ho1', hu'], by
      rw [hu'Val, ho1'Val, push_ok _ _ _ ho2, push_ok _ _ _ ho1, hx, hy]
      simp [alloc.vec.Vec.new, f]⟩
  have hvecUse : ∀ (args args' : Specret.Values) (us : alloc.vec.Vec ssa.ValId),
      args'.val = args.val.map f →
      opt.ir.push_all args.deref (alloc.vec.Vec.new ssa.ValId) = ok us →
      ∃ us', opt.ir.push_all args'.deref (alloc.vec.Vec.new ssa.ValId) = ok us' ∧ us'.val = us.val.map f := by
    intro args args' us hargs hu
    obtain ⟨us', hu', hu'Val⟩ := push_all_of_len (s2 := args'.deref) (b2 := alloc.vec.Vec.new ssa.ValId)
      (by simp [BeamcProofs.Ssa.deref_val, hargs]) rfl hu
    exact ⟨us', hu', by
      rw [hu'Val, FactOperands.append_uses hu]
      simp [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.new, hargs, f]⟩
  cases ins with
  | ConstSmall _ _ | ConstAtom _ _ | ConstNil _ | ConstFloatBits _ _
  | RecvPeek _ _ | RecvRemove | RedsCheck _ | HeapCheck _ | Line _ | ConstLiteral _ _ =>
    simp only [opt.ir.instr_subst_uses] at hsub
    have hEq := Result.ok_injective hsub
    subst hEq
    intro us hu
    simp only [opt.ir.instr_uses] at hu ⊢
    have hus := Result.ok_injective hu
    subst hus
    exact ⟨_, rfl, by simp [alloc.vec.Vec.new]⟩
  | BoxI64 d s | UnboxI64 d s _ | TupleGet d s _ | ConsHead d s | ConsTail d s =>
    simp only [opt.ir.instr_subst_uses] at hsub
    obtain ⟨s', hs', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    exact fun us hu => h1use s s' us (hr s s' hs') hu
  | Add d a b o | Sub d a b o | Mul d a b o =>
    simp only [opt.ir.instr_subst_uses] at hsub
    obtain ⟨a', ha', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨b', hb', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    exact fun us hu => h2use a b a' b' us (hr a a' ha') (hr b b' hb') hu
  | IntDiv d a b _ | IntRem d a b _
  | CmpEq d a b | CmpLt d a b | MakeCons d a b | Send d a b _ =>
    simp only [opt.ir.instr_subst_uses] at hsub
    obtain ⟨a', ha', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨b', hb', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    exact fun us hu => h2use a b a' b' us (hr a a' ha') (hr b b' hb') hu
  | RecvWait ot o =>
    cases ot with
    | none =>
      simp only [opt.ir.instr_subst_uses] at hsub
      cases Result.ok_injective hsub
      intro us hu
      simp only [opt.ir.instr_uses] at hu ⊢
      cases Result.ok_injective hu
      exact ⟨_, rfl, by simp [alloc.vec.Vec.new]⟩
    | some t =>
      simp only [opt.ir.instr_subst_uses] at hsub
      obtain ⟨t', ht', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
      cases Result.ok_injective hsub
      exact fun us hu => h1use t t' us (hr t t' ht') hu
  | MakeTuple d args _ | CallDirect d _ args _ | CallBif d _ _ args _ | MakeFun d _ args =>
    simp only [opt.ir.instr_subst_uses, lift, bind_ok] at hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hargs : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = args.val.map f := r_all_val hs1
    exact fun us hu => hvecUse args { slice := s1 } us hargs hu
  | CallApply d m fn args _ =>
    simp only [opt.ir.instr_subst_uses, lift, bind_ok] at hsub
    obtain ⟨m', hm', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨fn', hfn', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hargs : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = args.val.map f := r_all_val hs1
    intro us hu
    simp only [opt.ir.instr_uses] at hu ⊢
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
  | CallFun d fn args _ =>
    simp only [opt.ir.instr_subst_uses, lift, bind_ok] at hsub
    obtain ⟨fn', hfn', hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hargs : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = args.val.map f := r_all_val hs1
    intro us hu
    simp only [opt.ir.instr_uses] at hu ⊢
    obtain ⟨o1, ho1, hu⟩ := (bind_eq_ok _ _ _).mp hu
    obtain ⟨o1', ho1', ho1'Val⟩ := vec_push_of_len (x2 := fn') rfl ho1
    obtain ⟨us', hu', hu'Val⟩ := push_all_of_len (s2 := ({ slice := s1 } : alloc.vec.Vec ssa.ValId).deref)
      (b2 := o1') (by simp [BeamcProofs.Ssa.deref_val, hargs])
      (by rw [ho1'Val, push_ok _ _ _ ho1]; simp) hu
    refine ⟨us', by simp [ho1', hu'], ?_⟩
    rw [hu'Val, ho1'Val, FactOperands.append_uses hu, push_ok _ _ _ ho1, hr fn fn' hfn']
    simp [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.new, hargs, f]
  | Prim dsts op args ofail =>
    simp only [opt.ir.instr_subst_uses, lift, bind_ok] at hsub
    obtain ⟨s1, hs1, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hargs : ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val = args.val.map f := r_all_val hs1
    exact fun us hu => hvecUse args _ us hargs hu


end BeamcProofs.Opt.Extracted.Sroa.SubstReads
