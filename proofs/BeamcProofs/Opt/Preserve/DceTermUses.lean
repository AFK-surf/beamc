import BeamcProofs.Opt.Preserve.DceStruct
import BeamcProofs.Opt.FullPassSound.Dce.OperandFacts
/-
  The verifier's terminator uses after DCE.

  Every value the verifier reads at a DCE'd terminator is read at the original terminator,
  and is live: a non-edge operand is a terminator root, and a kept edge argument (of a
  `Jump`, `Branch` or `Switch` arm) sits at a live parameter (a parameter selected by the
  live mask, an entry parameter, or any parameter of a block without dead parameters).
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Dce
open BeamcProofs.Opt.FullPassSound.Gvn (verifierTerminatorUses verifier_append_operands)
open BeamcProofs.Opt.Extracted.InstDce (selectArguments)
open BeamcProofs.Opt.Extracted.InstDceLive (TerminatorRoot)

/-! ### The two extracted use enumerators -/

theorem tu_extend_ok (v : alloc.vec.Vec ssa.ValId) (s : Slice ssa.ValId)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    ∃ w, alloc.vec.Vec.extend_from_slice ssa.ValId.Insts.CoreCloneClone v s = ok w ∧
      w.val = v.val ++ s.val := by
  obtain ⟨c, hc, hcv, _⟩ := (spec_iff_ok _ _).1 (List.clone_spec
    (clone := ssa.ValId.Insts.CoreCloneClone.clone) (l := s.val) (fun _ _ => rfl))
  unfold alloc.vec.Vec.extend_from_slice
  have h' : v.length + s.length ≤ Usize.max := by simpa using h
  rw [dite_eq_left h']
  refine ⟨_, by rw [hc, bind_tc_ok], ?_⟩
  simp [alloc.vec.Vec.from, alloc.vec.Vec.val, hcv]

theorem tu_push_all_ok (s : Slice ssa.ValId) (out : alloc.vec.Vec ssa.ValId)
    (h : out.val.length + s.val.length ≤ Usize.max) :
    ∃ r, opt.ir.push_all out s = ok r ∧ r.val = out.val ++ s.val := by
  obtain ⟨r, hr, hv⟩ := push_all_suffix s out 0#usize (by simpa using h)
  exact ⟨r, hr, by simpa using hv⟩

theorem tu_push_ok (v : alloc.vec.Vec ssa.ValId) (x : ssa.ValId) (h : v.val.length < Usize.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] :=
  push_some v x h

/-! ### The switch-case loops -/

theorem verify_term_uses_loop_unfold (cases : alloc.vec.Vec ssa.SwitchCase)
    (out : alloc.vec.Vec ssa.ValId) (k : Std.Usize) :
    ssa.verify.term_uses_loop cases out k =
      (do
        let r ← ssa.verify.term_uses_loop.body cases out k
        match r with
        | ControlFlow.cont (a, c) => ssa.verify.term_uses_loop cases a c
        | ControlFlow.done z => ok z) := by
  conv_lhs => unfold ssa.verify.term_uses_loop; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨a, c⟩ | z <;> rfl

theorem opt_term_uses_loop_unfold (cases : alloc.vec.Vec ssa.SwitchCase)
    (out : alloc.vec.Vec ssa.ValId) (k : Std.Usize) :
    opt.ir.term_uses_loop cases out k =
      (do
        let r ← opt.ir.term_uses_loop.body cases out k
        match r with
        | ControlFlow.cont (a, c) => opt.ir.term_uses_loop cases a c
        | ControlFlow.done z => ok z) := by
  conv_lhs => unfold opt.ir.term_uses_loop; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨a, c⟩ | z <;> rfl

/-- From a successful run: the verifier's switch-case loop appends every case's arguments. -/
theorem verify_term_uses_loop_eq (cases : alloc.vec.Vec ssa.SwitchCase)
    (out r : alloc.vec.Vec ssa.ValId)
    (h : ssa.verify.term_uses_loop cases out 0#usize = ok r) :
    r.val = out.val ++ cases.val.flatMap (fun c => c.args.val) := by
  unfold ssa.verify.term_uses_loop at h
  refine loop_ind _ (fun (z : alloc.vec.Vec ssa.ValId × Std.Usize) => cases.val.length - z.2.val)
    (fun z => z.2.val ≤ cases.val.length ∧
      z.1.val = out.val ++ (cases.val.take z.2.val).flatMap (fun c => c.args.val))
    (fun r => r.val = out.val ++ cases.val.flatMap (fun c => c.args.val)) ?_ _ _
    ⟨by simp, by simp⟩ h
  rintro ⟨o, k⟩ ⟨hk, ho⟩
  simp only at hk ho
  constructor
  · intro y hy
    simp only [ssa.verify.term_uses_loop.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      have : k.val = cases.val.length := by
        have : ¬ k.val < cases.val.length := by simpa using hge
        omega
      rw [ho, this, List.take_length]
  · intro x' hx'
    simp only [ssa.verify.term_uses_loop.body] at hx'
    split at hx'
    · rename_i hlt
      rw [bind_eq_ok] at hx'; obtain ⟨sc, hsc, hx'⟩ := hx'
      obtain ⟨hil, rfl⟩ := vidx_ok _ _ _ hsc
      rw [bind_eq_ok] at hx'; obtain ⟨o1, ho1, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok _ _ hk1
      refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
      simp only
      rw [verifier_append_operands ho1, ho, hk1v, List.take_add_one, List.getElem?_eq_getElem hil,
        Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
    · simp at hx'

/-- The verifier's switch-case loop succeeds when the operands fit. -/
theorem verify_term_uses_loop_ok (cases : alloc.vec.Vec ssa.SwitchCase) :
    ∀ (n : Nat) (out : alloc.vec.Vec ssa.ValId) (k : Std.Usize),
      cases.val.length - k.val = n → k.val ≤ cases.val.length →
      out.val.length + ((cases.val.drop k.val).flatMap (fun c => c.args.val)).length ≤ Usize.max →
      ∃ r, ssa.verify.term_uses_loop cases out k = ok r ∧
        r.val = out.val ++ (cases.val.drop k.val).flatMap (fun c => c.args.val) := by
  intro n
  induction n with
  | zero =>
    intro out k hn hk _
    have hend : k.val = cases.val.length := by omega
    have : ¬ k < cases.len := by
      simp only [alloc.vec.Vec.len, UScalar.lt_equiv]; scalar_tac
    refine ⟨out, ?_, by simp [hend]⟩
    rw [verify_term_uses_loop_unfold]
    refine (bind_eq_ok _ _ _).mpr ⟨ControlFlow.done out, ?_, rfl⟩
    simp [ssa.verify.term_uses_loop.body, this]
  | succ n ih =>
    intro out k hn hk hlen
    have hlt : k.val < cases.val.length := by omega
    obtain ⟨k1, hk1, hk1v⟩ : ∃ k1 : Std.Usize, k + 1#usize = ok k1 ∧ k1.val = k.val + 1 := by
      have : k + 1#usize ⦃ k1 => k1.val = k.val + 1 ⦄ := by step; scalar_tac
      obtain ⟨k1, h1, h2⟩ := (spec_iff_ok _ _).1 this
      exact ⟨k1, h1, h2⟩
    have hc : k < alloc.vec.Vec.len cases := by
      simp only [alloc.vec.Vec.len, UScalar.lt_equiv]; scalar_tac
    have hdrop := List.drop_eq_getElem_cons hlt
    simp only [hdrop, List.flatMap_cons, List.length_append] at hlen
    obtain ⟨out1, hext, hout1⟩ := tu_extend_ok out (alloc.vec.Vec.deref cases.val[k.val].args)
      (by simp only [deref_val]; omega)
    obtain ⟨r, hr, hrv⟩ := ih out1 k1 (by omega) (by omega)
      (by rw [hout1, hk1v, List.length_append]; simp only [deref_val]; omega)
    refine ⟨r, ?_, ?_⟩
    · rw [verify_term_uses_loop_unfold]
      refine (bind_eq_ok _ _ _).mpr ⟨ControlFlow.cont (out1, k1), ?_, hr⟩
      simp only [ssa.verify.term_uses_loop.body, hc, ↓reduceIte]
      refine (bind_eq_ok _ _ _).mpr ⟨cases.val[k.val], vec_index_ok cases k hlt, ?_⟩
      refine (bind_eq_ok _ _ _).mpr ⟨out1, hext, ?_⟩
      exact (bind_eq_ok _ _ _).mpr ⟨k1, hk1, rfl⟩
    · rw [hrv, hout1, hk1v, hdrop, List.flatMap_cons]
      simp only [deref_val, List.append_assoc]
      try exact rfl

/-- The optimizer's switch-case loop succeeds when the operands fit. -/
theorem opt_term_uses_loop_ok (cases : alloc.vec.Vec ssa.SwitchCase) :
    ∀ (n : Nat) (out : alloc.vec.Vec ssa.ValId) (k : Std.Usize),
      cases.val.length - k.val = n → k.val ≤ cases.val.length →
      out.val.length + ((cases.val.drop k.val).flatMap (fun c => c.args.val)).length ≤ Usize.max →
      ∃ r, opt.ir.term_uses_loop cases out k = ok r ∧
        r.val = out.val ++ (cases.val.drop k.val).flatMap (fun c => c.args.val) := by
  intro n
  induction n with
  | zero =>
    intro out k hn hk _
    have hend : k.val = cases.val.length := by omega
    have : ¬ k < cases.len := by
      simp only [alloc.vec.Vec.len, UScalar.lt_equiv]; scalar_tac
    refine ⟨out, ?_, by simp [hend]⟩
    rw [opt_term_uses_loop_unfold]
    refine (bind_eq_ok _ _ _).mpr ⟨ControlFlow.done out, ?_, rfl⟩
    simp [opt.ir.term_uses_loop.body, this]
  | succ n ih =>
    intro out k hn hk hlen
    have hlt : k.val < cases.val.length := by omega
    obtain ⟨k1, hk1, hk1v⟩ : ∃ k1 : Std.Usize, k + 1#usize = ok k1 ∧ k1.val = k.val + 1 := by
      have : k + 1#usize ⦃ k1 => k1.val = k.val + 1 ⦄ := by step; scalar_tac
      obtain ⟨k1, h1, h2⟩ := (spec_iff_ok _ _).1 this
      exact ⟨k1, h1, h2⟩
    have hc : k < alloc.vec.Vec.len cases := by
      simp only [alloc.vec.Vec.len, UScalar.lt_equiv]; scalar_tac
    have hdrop := List.drop_eq_getElem_cons hlt
    simp only [hdrop, List.flatMap_cons, List.length_append] at hlen
    obtain ⟨out1, hext, hout1⟩ := tu_push_all_ok (alloc.vec.Vec.deref cases.val[k.val].args) out
      (by simp only [deref_val]; omega)
    obtain ⟨r, hr, hrv⟩ := ih out1 k1 (by omega) (by omega)
      (by rw [hout1, hk1v, List.length_append]; simp only [deref_val]; omega)
    refine ⟨r, ?_, ?_⟩
    · rw [opt_term_uses_loop_unfold]
      refine (bind_eq_ok _ _ _).mpr ⟨ControlFlow.cont (out1, k1), ?_, hr⟩
      simp only [opt.ir.term_uses_loop.body, hc, ↓reduceIte]
      refine (bind_eq_ok _ _ _).mpr ⟨cases.val[k.val], vec_index_ok cases k hlt, ?_⟩
      refine (bind_eq_ok _ _ _).mpr ⟨out1, hext, ?_⟩
      exact (bind_eq_ok _ _ _).mpr ⟨k1, hk1, rfl⟩
    · rw [hrv, hout1, hk1v, hdrop, List.flatMap_cons]
      simp only [deref_val, List.append_assoc]
      try exact rfl

/-- The verifier enumerates the operands of a terminator in `verifierTerminatorUses` order. -/
theorem verify_term_uses_eq {t : ssa.SsaTerm} {values : alloc.vec.Vec ssa.ValId}
    (computed : ssa.verify.term_uses t (alloc.vec.Vec.new ssa.ValId) = ok values) :
    values.val = verifierTerminatorUses t := by
  cases t
  case Switch v kind cs d da =>
    simp only [verifierTerminatorUses, ssa.verify.term_uses] at computed ⊢
    rw [bind_eq_ok] at computed; obtain ⟨o1, h1, computed⟩ := computed
    rw [bind_eq_ok] at computed; obtain ⟨o2, h2, computed⟩ := computed
    rw [verifier_append_operands computed, verify_term_uses_loop_eq _ _ _ h2, push_ok _ _ _ h1]
    simp [alloc.vec.Vec.new, List.append_assoc]
  all_goals simp only [verifierTerminatorUses, ssa.verify.term_uses] at computed ⊢
  all_goals
    repeat' first
      | change Std.bind _ _ = _ at computed
        rw [bind_eq_ok] at computed
        obtain ⟨_, more, computed⟩ := computed
        first
        | replace more := push_ok _ _ _ more
        | replace more := verifier_append_operands more
  all_goals
    first
    | replace computed := push_ok _ _ _ computed
    | replace computed := verifier_append_operands computed
    | cases Result.ok_injective computed
  all_goals
    simp_all (config := {failIfUnchanged := false}) only [alloc.vec.Vec.new, alloc.vec.Vec.val,
      alloc.vec.Vec.from, Slice.from_val, List.nil_append, List.cons_append]

/-- The verifier's enumeration succeeds when the operand list fits. -/
theorem verify_term_uses_ok (t : ssa.SsaTerm)
    (hl : (verifierTerminatorUses t).length ≤ Usize.max) :
    ∃ values, ssa.verify.term_uses t (alloc.vec.Vec.new ssa.ValId) = ok values ∧
      values.val = verifierTerminatorUses t := by
  have one : (1 : Nat) ≤ Usize.max := by scalar_tac
  cases t with
  | Switch v kind cs d da =>
    have hl' := hl
    simp only [verifierTerminatorUses, List.length_cons, List.length_append] at hl'
    obtain ⟨w1, hw1, hw1v⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) v (by simp; omega)
    have e : (0#usize : Std.Usize).val = 0 := by simp
    have hn : (alloc.vec.Vec.new ssa.ValId).val.length = 0 := by simp
    obtain ⟨w2, hw2, hw2v⟩ := verify_term_uses_loop_ok cs cs.val.length w1 0#usize (by simp)
      (by simp) (by
        rw [hw1v, e, List.drop_zero, List.length_append, List.length_singleton, hn]
        omega)
    obtain ⟨w3, hw3, hw3v⟩ := tu_extend_ok w2 da.deref (by
      rw [hw2v, hw1v, e, List.drop_zero, deref_val, List.length_append, List.length_append,
        List.length_singleton, hn]
      omega)
    refine ⟨w3, ?_, ?_⟩
    · simp only [ssa.verify.term_uses]
      refine (bind_eq_ok _ _ _).mpr ⟨w1, hw1, ?_⟩
      refine (bind_eq_ok _ _ _).mpr ⟨w2, hw2, ?_⟩
      exact hw3
    · rw [hw3v, hw2v, hw1v, e, List.drop_zero]
      simp [verifierTerminatorUses]
  | Unreachable => exact ⟨_, rfl, rfl⟩
  | Return a | Jump _ a | TailCallDirect _ a | TailCallBif _ _ a =>
    simp only [verifierTerminatorUses] at hl ⊢
    obtain ⟨w, hw, hwv⟩ := tu_extend_ok (alloc.vec.Vec.new ssa.ValId) a.deref (by simp)
    exact ⟨w, by simp only [ssa.verify.term_uses, ssa.verify.extend_vals]; exact hw, by rw [hwv]; simp⟩
  | Raise _ r =>
    obtain ⟨w, hw, hwv⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) r (by simp; omega)
    exact ⟨w, by simp only [ssa.verify.term_uses]; exact hw, by simpa [verifierTerminatorUses] using hwv⟩
  | Branch c _ ys _ ns =>
    simp only [verifierTerminatorUses, List.length_cons, List.length_append] at hl ⊢
    obtain ⟨w1, hw1, hw1v⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) c (by simp; omega)
    obtain ⟨w2, hw2, hw2v⟩ := tu_extend_ok w1 ys.deref (by simp [hw1v]; omega)
    obtain ⟨w3, hw3, hw3v⟩ := tu_extend_ok w2 ns.deref (by simp [hw2v, hw1v]; omega)
    refine ⟨w3, ?_, by simp [hw3v, hw2v, hw1v]⟩
    simp only [ssa.verify.term_uses, ssa.verify.extend_vals]
    simp [hw1, hw2, hw3]
  | TailCallApply m fn a =>
    simp only [verifierTerminatorUses, List.length_cons] at hl ⊢
    obtain ⟨w1, hw1, hw1v⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) m (by simp; omega)
    obtain ⟨w2, hw2, hw2v⟩ := tu_push_ok w1 fn (by simp [hw1v]; omega)
    obtain ⟨w3, hw3, hw3v⟩ := tu_extend_ok w2 a.deref (by simp [hw2v, hw1v]; omega)
    refine ⟨w3, ?_, by simp [hw3v, hw2v, hw1v]⟩
    simp only [ssa.verify.term_uses, ssa.verify.extend_vals]
    simp [hw1, hw2, hw3]
  | TailCallFun fn a =>
    simp only [verifierTerminatorUses, List.length_cons] at hl ⊢
    obtain ⟨w1, hw1, hw1v⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) fn (by simp; omega)
    obtain ⟨w2, hw2, hw2v⟩ := tu_extend_ok w1 a.deref (by simp [hw1v]; omega)
    refine ⟨w2, ?_, by simp [hw2v, hw1v]⟩
    simp only [ssa.verify.term_uses, ssa.verify.extend_vals]
    simp [hw1, hw2]

/-- The optimizer's enumeration succeeds with the same list when it fits. -/
theorem opt_term_uses_ok (t : ssa.SsaTerm)
    (hl : (verifierTerminatorUses t).length ≤ Usize.max) :
    ∃ values, opt.ir.term_uses t (alloc.vec.Vec.new ssa.ValId) = ok values ∧
      values.val = verifierTerminatorUses t := by
  have one : (1 : Nat) ≤ Usize.max := by scalar_tac
  cases t with
  | Switch v kind cs d da =>
    have hl' := hl
    simp only [verifierTerminatorUses, List.length_cons, List.length_append] at hl'
    obtain ⟨w1, hw1, hw1v⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) v (by simp; omega)
    have e : (0#usize : Std.Usize).val = 0 := by simp
    have hn : (alloc.vec.Vec.new ssa.ValId).val.length = 0 := by simp
    obtain ⟨w2, hw2, hw2v⟩ := opt_term_uses_loop_ok cs cs.val.length w1 0#usize (by simp)
      (by simp) (by
        rw [hw1v, e, List.drop_zero, List.length_append, List.length_singleton, hn]
        omega)
    obtain ⟨w3, hw3, hw3v⟩ := tu_push_all_ok da.deref w2 (by
      rw [hw2v, hw1v, e, List.drop_zero, deref_val, List.length_append, List.length_append,
        List.length_singleton, hn]
      omega)
    refine ⟨w3, ?_, ?_⟩
    · simp only [opt.ir.term_uses]
      refine (bind_eq_ok _ _ _).mpr ⟨w1, hw1, ?_⟩
      refine (bind_eq_ok _ _ _).mpr ⟨w2, hw2, ?_⟩
      exact hw3
    · rw [hw3v, hw2v, hw1v, e, List.drop_zero]
      simp [verifierTerminatorUses]
  | Unreachable => exact ⟨_, rfl, rfl⟩
  | Return a | Jump _ a | TailCallDirect _ a | TailCallBif _ _ a =>
    simp only [verifierTerminatorUses] at hl ⊢
    obtain ⟨w, hw, hwv⟩ := tu_push_all_ok a.deref (alloc.vec.Vec.new ssa.ValId) (by simp)
    exact ⟨w, by simp only [opt.ir.term_uses]; exact hw, by rw [hwv]; simp⟩
  | Raise _ r =>
    obtain ⟨w, hw, hwv⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) r (by simp; omega)
    exact ⟨w, by simp only [opt.ir.term_uses]; exact hw, by simpa [verifierTerminatorUses] using hwv⟩
  | Branch c _ ys _ ns =>
    simp only [verifierTerminatorUses, List.length_cons, List.length_append] at hl ⊢
    obtain ⟨w1, hw1, hw1v⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) c (by simp; omega)
    obtain ⟨w2, hw2, hw2v⟩ := tu_push_all_ok ys.deref w1 (by simp [hw1v]; omega)
    obtain ⟨w3, hw3, hw3v⟩ := tu_push_all_ok ns.deref w2 (by simp [hw2v, hw1v]; omega)
    refine ⟨w3, ?_, by simp [hw3v, hw2v, hw1v]⟩
    simp only [opt.ir.term_uses]
    simp [hw1, hw2, hw3]
  | TailCallApply m fn a =>
    simp only [verifierTerminatorUses, List.length_cons] at hl ⊢
    obtain ⟨w1, hw1, hw1v⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) m (by simp; omega)
    obtain ⟨w2, hw2, hw2v⟩ := tu_push_ok w1 fn (by simp [hw1v]; omega)
    obtain ⟨w3, hw3, hw3v⟩ := tu_push_all_ok a.deref w2 (by simp [hw2v, hw1v]; omega)
    refine ⟨w3, ?_, by simp [hw3v, hw2v, hw1v]⟩
    simp only [opt.ir.term_uses]
    simp [hw1, hw2, hw3]
  | TailCallFun fn a =>
    simp only [verifierTerminatorUses, List.length_cons] at hl ⊢
    obtain ⟨w1, hw1, hw1v⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) fn (by simp; omega)
    obtain ⟨w2, hw2, hw2v⟩ := tu_push_all_ok a.deref w1 (by simp [hw1v]; omega)
    refine ⟨w2, ?_, by simp [hw2v, hw1v]⟩
    simp only [opt.ir.term_uses]
    simp [hw1, hw2]

/-- A verifier operand of a terminator other than `Jump`/`Branch`/`Switch` is a terminator root. -/
theorem root_of_plain {t : ssa.SsaTerm} (hs : ∀ v k c d da, t ≠ .Switch v k c d da)
    (hj : ∀ d a, t ≠ .Jump d a) (hbr : ∀ c y ys n ns, t ≠ .Branch c y ys n ns)
    (hl : (verifierTerminatorUses t).length ≤ Usize.max)
    {v : ssa.ValId} (hv : v ∈ verifierTerminatorUses t) : TerminatorRoot t v.val := by
  obtain ⟨r, hr, hrv⟩ := opt_term_uses_ok t hl
  rw [← hrv] at hv
  cases t with
  | Jump d a => exact (hj d a rfl).elim
  | Branch c y ys n ns => exact (hbr c y ys n ns rfl).elim
  | Switch v k c d da => exact (hs v k c d da rfl).elim
  | _ =>
    simp only [TerminatorRoot]
    exact ⟨r, hr, (⟨v, hv, rfl⟩ : ∃ x ∈ r.val, x.val = v.val)⟩

/-- Lengths of two `flatMap`s compared pointwise. -/
theorem flatMap_length_pointwise {α : Type} (F G : α → List ssa.ValId) :
    ∀ (l1 l2 : List α), l1.length = l2.length →
      (∀ i (h1 : i < l1.length) (h2 : i < l2.length), (F l1[i]).length ≤ (G l2[i]).length) →
      (l1.flatMap F).length ≤ (l2.flatMap G).length
  | [], [], _, _ => le_refl _
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: r1, b :: r2, h, hp => by
    simp only [List.flatMap_cons, List.length_append]
    have h0 : (F a).length ≤ (G b).length := hp 0 (by simp) (by simp)
    have := flatMap_length_pointwise F G r1 r2 (by simpa using h)
      (fun i h1 h2 => hp (i + 1) (by simpa using h1) (by simpa using h2))
    omega

/-! ### A normal arm after DCE -/

/-- The arguments DCE keeps on a normal arm are original arguments, and live. -/
theorem dce_arm_kept {f g : ssa.SsaFunction} (sel : Selection f g)
    (locations : ProductionDefinitions f sel.defs)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (width : ∀ block ∈ f.blocks.val, block.params.val.length ≤ 2 ^ 32)
    {b : Nat} (hb : b < f.blocks.val.length) {arm : U32} {t : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} {args' : List ssa.ValId}
    (listed : (arm, t, args) ∈ referenceArmsAll f.blocks.val[b].term)
    (edge : EdgeOK f t args.val)
    (after : argumentsAllAt g.blocks b arm = some args') :
    args'.length ≤ args.val.length ∧ ∀ v ∈ args', v ∈ args.val ∧ bmem sel.live v.val = true := by
  obtain ⟨ht, hl, _⟩ := edge
  have harm := dce_arm sel fit hb listed ht
  rw [after] at harm
  -- an argument at a live parameter is live
  have argLive : ∀ k (hk : k < args.val.length) (hk' : k < f.blocks.val[t.val].params.val.length),
      bmem sel.live (f.blocks.val[t.val].params.val[k]).val = true →
      bmem sel.live (args.val[k]).val = true := by
    intro k hk hk' needed
    have hb32 : b < 2 ^ UScalarTy.U32.numBits := by change b < 2 ^ 32; omega
    have hk32 : k < 2 ^ UScalarTy.U32.numBits := by
      change k < 2 ^ 32
      have := width _ (List.getElem_mem ht)
      omega
    have hP : (UScalar.ofNatCore b hb32 : U32).val = b := UScalar.ofNatCore_val_eq hb32
    have hK : (UScalar.ofNatCore k hk32 : U32).val = k := UScalar.ofNatCore_val_eq hk32
    exact edge_input_live_all sel locations fit
      (pred := UScalar.ofNatCore b hb32) (index := UScalar.ofNatCore k hk32)
      (by rw [hP]; exact List.getElem?_eq_getElem hb)
      (List.getElem?_eq_getElem ht) listed
      (by rw [hK]; exact List.getElem?_eq_getElem hk')
      (by rw [hK]; exact List.getElem?_eq_getElem hk) needed
  split at harm
  · -- filtered by the live mask
    simp only [filteredAt, Option.map_some, Option.some.injEq] at harm
    subst harm
    have hlen := select_length sel.live _ args.val hl
    refine ⟨by rw [hlen, ← hl]; exact List.length_filter_le _ _, fun v hv => ?_⟩
    have z := select_zip sel.live _ args.val hl
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    have hj' : j < (f.blocks.val[t.val].params.val.filter (fun id => bmem sel.live id.val)).length := by
      omega
    have hmem : ((f.blocks.val[t.val].params.val.filter (fun id => bmem sel.live id.val))[j], v) ∈
        (f.blocks.val[t.val].params.val.filter (fun id => bmem sel.live id.val)).zip
          (selectArguments args.val
            (f.blocks.val[t.val].params.val.map (fun id => bmem sel.live id.val)) args.val.length) := by
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp; omega, by simp [hjv]⟩
    rw [z, List.mem_filter] at hmem
    obtain ⟨hz, hlive⟩ := hmem
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hz
    have hk1 : k < args.val.length := by simp at hk; omega
    have hk2 : k < f.blocks.val[t.val].params.val.length := by simp at hk; omega
    simp only [List.getElem_zip, Prod.mk.injEq] at hkv
    obtain ⟨hp, ha⟩ := hkv
    refine ⟨ha ▸ List.getElem_mem hk1, ?_⟩
    rw [← ha]
    apply argLive k hk1 hk2
    rw [hp]
    simpa using hlive
  · -- unchanged
    rename_i c
    cases Option.some.inj harm
    refine ⟨le_refl _, fun v hv => ⟨hv, ?_⟩⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    have hk2 : k < f.blocks.val[t.val].params.val.length := by omega
    apply argLive k hk hk2
    by_cases t0 : t.val = 0
    · -- the entry block keeps its parameters, all of which are live
      have hentry : f.blocks.val[t.val] = sel.entry := by
        have e := sel.entryAt
        rw [← t0, List.getElem?_eq_getElem ht] at e
        exact Option.some.inj e
      apply sel.abi_param_live
      rw [← hentry]
      exact List.getElem_mem hk2
    · -- no dead parameter
      by_contra hdead
      apply c
      refine ⟨t0, List.any_eq_true.mpr ⟨_, List.getElem_mem hk2, ?_⟩⟩
      simpa using hdead

/-! ### Terminator uses -/

theorem dce_term_uses_key {f g : ssa.SsaFunction} (sel : Selection f g)
    (locations : ProductionDefinitions f sel.defs)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (width : ∀ block ∈ f.blocks.val, block.params.val.length ≤ 2 ^ 32)
    {b : Nat} (hb : b < f.blocks.val.length) {tf tg : ssa.SsaTerm}
    (htf : f.blocks.val[b].term = tf)
    (hshape : termShapeAll tg = termShapeAll tf)
    (argsG : ∀ arm, argumentsAllAt g.blocks b arm = armArgumentsAll tg arm)
    (edge : TermOK f tf)
    (hlenF : (verifierTerminatorUses tf).length ≤ Usize.max) :
    (verifierTerminatorUses tg).length ≤ (verifierTerminatorUses tf).length ∧
      ∀ v ∈ verifierTerminatorUses tg,
        v ∈ verifierTerminatorUses tf ∧ bmem sel.live v.val = true := by
  have rootLive : ∀ id, TerminatorRoot tf id → bmem sel.live id = true := fun id r =>
    sel.terminator_root_live (List.getElem_mem hb) (htf ▸ r)
  have armK : ∀ {arm : U32} {t : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
      {args' : List ssa.ValId}, (arm, t, args) ∈ referenceArmsAll tf → EdgeOK f t args.val →
      armArgumentsAll tg arm = some args' →
      args'.length ≤ args.val.length ∧ ∀ v ∈ args', v ∈ args.val ∧ bmem sel.live v.val = true :=
    fun listed e after => dce_arm_kept sel locations fit width hb (htf ▸ listed) e
      (by rw [argsG]; exact after)
  obtain ⟨arms, ran⟩ := in_edges_term_arms fit sel.incoming _ (List.getElem_mem hb)
  rw [htf] at ran
  have ne : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by
    unfold opt.ir.ARM_ELSE opt.ir.ARM_THEN ssa.TERM_ARM_ELSE ssa.TERM_ARM_THEN; decide
  cases tf <;> cases tg <;> simp only [termShapeAll, reduceCtorEq] at hshape
  case Switch.Switch v k cs d da v' k' cs' d' da' =>
    rw [ssa.SsaTerm.Switch.injEq] at hshape
    obtain ⟨rfl, rfl, hcs, rfl, -⟩ := hshape
    have hcs' : cs'.val.map eraseCase = cs.val.map eraseCase := by
      have := congrArg alloc.vec.Vec.val hcs
      rwa [alloc.vec.Vec.from_val, alloc.vec.Vec.from_val] at this
    have hlen : cs'.val.length = cs.val.length := by
      simpa using congrArg List.length hcs'
    have fits := switch_arms_fit ran
    have fits' : cs'.val.length + 4 ≤ 2 ^ 32 := hlen ▸ fits
    obtain ⟨eCases, eDefault⟩ := edge
    have caseK : ∀ i (hi : i < cs.val.length) (hi' : i < cs'.val.length),
        cs'.val[i].args.val.length ≤ cs.val[i].args.val.length ∧
          ∀ x ∈ cs'.val[i].args.val, x ∈ cs.val[i].args.val ∧ bmem sel.live x.val = true :=
      fun i hi hi' => armK (switch_case_listed fits hi) (eCases _ (List.getElem_mem hi))
        (reference_arm_arguments_all (switch_case_listed fits' hi'))
    obtain ⟨hlD, hmD⟩ := armK (switch_default_listed fits) eDefault
      (reference_arm_arguments_all (switch_default_listed fits'))
    have hlC : (cs'.val.flatMap fun c => c.args.val).length ≤
        (cs.val.flatMap fun c => c.args.val).length :=
      flatMap_length_pointwise _ _ _ _ hlen (fun i h1 h2 => (caseK i h2 h1).1)
    simp only [verifierTerminatorUses, List.length_cons, List.length_append, List.mem_cons,
      List.mem_append, List.mem_flatMap]
    refine ⟨by omega, fun x hx => ?_⟩
    rcases hx with rfl | ⟨c', hc', hx⟩ | hx
    · exact ⟨.inl rfl, rootLive _ rfl⟩
    · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hc'
      have hi : i < cs.val.length := hlen ▸ hi'
      obtain ⟨m, l⟩ := (caseK i hi hi').2 x hx
      exact ⟨.inr (.inl ⟨cs.val[i], List.getElem_mem hi, m⟩), l⟩
    · exact ⟨.inr (.inr (hmD x hx).1), (hmD x hx).2⟩
  all_goals cases hshape
  case Jump.Jump t args args' =>
    obtain ⟨hl, hm⟩ := armK (arm := opt.ir.ARM_JUMP) (args' := args'.val)
      (by simp [referenceArmsAll]) edge (by simp [armArgumentsAll])
    exact ⟨hl, hm⟩
  case Branch.Branch c y ys n ns ys' ns' =>
    obtain ⟨-, e1, e2⟩ := edge
    obtain ⟨hl1, hm1⟩ := armK (arm := opt.ir.ARM_THEN) (args' := ys'.val)
      (by simp [referenceArmsAll]) e1 (by simp [armArgumentsAll])
    obtain ⟨hl2, hm2⟩ := armK (arm := opt.ir.ARM_ELSE) (args' := ns'.val)
      (by simp [referenceArmsAll]) e2 (by simp [armArgumentsAll, ne])
    simp only [verifierTerminatorUses, List.length_cons, List.length_append, List.mem_cons,
      List.mem_append]
    refine ⟨by omega, fun v hv => ?_⟩
    rcases hv with rfl | hv | hv
    · exact ⟨.inl rfl, rootLive _ rfl⟩
    · exact ⟨.inr (.inl (hm1 v hv).1), (hm1 v hv).2⟩
    · exact ⟨.inr (.inr (hm2 v hv).1), (hm2 v hv).2⟩
  all_goals
    refine ⟨le_refl _, fun v hv => ⟨hv, rootLive _ (root_of_plain ?_ ?_ ?_ hlenF hv)⟩⟩
    · intro _ _ _ _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ _ _ _ h; cases h

/-- Every value the verifier reads at a terminator after DCE is read at the original
terminator and is live (`Switch` terminators included). -/
theorem dce_term_uses {f g : ssa.SsaFunction} (sel : FullPassSound.Dce.Selection f g)
    (locations : FullPassSound.Dce.ProductionDefinitions f sel.defs)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (edges : ∀ b (hb : b < f.blocks.val.length), BeamcProofs.Ssa.TermOK f f.blocks.val[b].term)
    (width : ∀ block ∈ f.blocks.val, block.params.val.length ≤ 2 ^ 32)
    {b : Nat} (hb : b < f.blocks.val.length) (hbg : b < g.blocks.val.length)
    (checked : ∃ uses, ssa.verify.term_uses f.blocks.val[b].term (alloc.vec.Vec.new _) = ok uses) :
    ∃ uses', ssa.verify.term_uses g.blocks.val[b].term (alloc.vec.Vec.new _) = ok uses' ∧
      ∀ v ∈ uses'.val, (∃ uses, ssa.verify.term_uses f.blocks.val[b].term (alloc.vec.Vec.new _) = ok uses ∧
          v ∈ uses.val) ∧
        BeamcCore.Opt.InterfProofs.bmem sel.live v.val = true := by
  have shapes := (parameter_sweep_all sel fit).1
  have hshape := congrArg (fun l => l[b]?) shapes
  simp only [shapesAll, List.getElem?_map, List.getElem?_eq_getElem hb,
    List.getElem?_eq_getElem hbg, Option.map_some, Option.some.injEq, Function.comp] at hshape
  have argsG : ∀ arm, argumentsAllAt g.blocks b arm = armArgumentsAll g.blocks.val[b].term arm := by
    intro arm; simp [argumentsAllAt, List.getElem?_eq_getElem hbg]
  obtain ⟨uses, huses⟩ := checked
  have husesv := verify_term_uses_eq huses
  have hlenF : (verifierTerminatorUses f.blocks.val[b].term).length ≤ Usize.max := by
    rw [← husesv]; exact uses.property
  obtain ⟨hlen, key⟩ := dce_term_uses_key sel locations fit width hb rfl hshape argsG
    (edges b hb) hlenF
  obtain ⟨u', hu', hu'v⟩ := verify_term_uses_ok g.blocks.val[b].term (by omega)
  refine ⟨u', hu', fun v hv => ?_⟩
  rw [hu'v] at hv
  obtain ⟨m, l⟩ := key v hv
  exact ⟨⟨uses, huses, by rw [husesv]; exact m⟩, l⟩

end BeamcProofs.Opt.Preserve
