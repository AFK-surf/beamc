/-
Exception-freedom, part 2: the greatest-fixpoint specification and `compute_nothrow_in`.
-/
import BeamcProofs.Opt.Nothrow.Summary

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.NothrowProofs
open BeamcCore.Opt

/-! ## The greatest-fixpoint specification -/

/-- Summary used past the end of a summary list (never read under `sums.length = n`). -/
def dflt : mach.NothrowSummary := { «local» := true, callees := alloc.vec.Vec.new _ }

/-- `S` is a post-fixpoint of the exception-freedom functional: every function marked in `S`
cannot raise on its own and calls only functions inside the program that are marked in `S`. -/
def Postfix (sums : List mach.NothrowSummary) (S : List Bool) : Prop :=
  S.length = sums.length ∧ ∀ i, i < sums.length → S.getD i false = true →
    fnOK sums.length S (sums.getD i dflt) = true

/-- `nt` is the greatest post-fixpoint (the greatest fixpoint, pointwise). -/
def IsGfp (sums : List mach.NothrowSummary) (nt : List Bool) : Prop :=
  Postfix sums nt ∧ ∀ S, Postfix sums S → ∀ i, S.getD i false = true → nt.getD i false = true

def Le (S T : List Bool) : Prop := ∀ i, S.getD i false = true → T.getD i false = true

theorem cgood_mono {n S T} (h : Le S T) (c : Std.U32) : cgood n S c = true → cgood n T c = true := by
  simp only [cgood, Bool.and_eq_true, decide_eq_true_eq]
  exact fun ⟨h1, h2⟩ => ⟨h1, h _ h2⟩

theorem fnOK_mono {n S T} (h : Le S T) (s : mach.NothrowSummary) : fnOK n S s = true → fnOK n T s = true := by
  simp only [fnOK, Bool.and_eq_true, List.all_eq_true]
  exact fun ⟨h1, h2⟩ => ⟨h1, fun c hc => cgood_mono h c (h2 c hc)⟩

/-- The greatest post-fixpoint is unique. -/
theorem IsGfp.unique {sums a b} (ha : IsGfp sums a) (hb : IsGfp sums b) : a = b := by
  apply List.ext_getElem (by rw [ha.1.1, hb.1.1])
  intro i h1 h2
  have e1 := ha.2 b hb.1 i
  have e2 := hb.2 a ha.1 i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at e1 e2
  cases h : a[i] <;> cases h' : b[i] <;> simp_all

/-! ## `compute_nothrow` -/

/-- One Gauss–Seidel step of `compute_nothrow`'s inner loop. -/
def roundStep (sums : List mach.NothrowSummary) (st : List Bool × Bool) (i : Nat) : List Bool × Bool :=
  if st.1.getD i false && !fnOK sums.length st.1 (sums.getD i dflt) then (st.1.set i false, true) else st

theorem round_loop {T : Type} (inst : mach.FuncTable T) (fs : T) (fns : List ssa.SsaFunction)
    (sums : List mach.NothrowSummary) (hlen : sums.length = fns.length)
    (hsum : ∀ i (h : i < fns.length), mach.nothrow_summary fns[i] = ok (sums.getD i dflt))
    (hfunc : ∀ (i : Usize) (h : i.val < fns.length), inst.func fs i = ok fns[i.val]) (nn : Usize)
    (hnn : nn.val = fns.length) :
    ∀ m (i : Usize) (nt : alloc.vec.Vec Bool) ch, fns.length - i.val = m →
      i.val ≤ fns.length → nt.val.length = fns.length →
      ∃ w ch', mach.compute_nothrow_in_loop0_loop0 inst fs nn nt ch i = ok (w, ch') ∧
        (w.val, ch') = (List.range' i.val (fns.length - i.val)).foldl (roundStep sums) (nt.val, ch) := by
  intro m
  induction m with
  | zero =>
    intro i nt ch hm hi hnt
    refine ⟨nt, ch, ?_, by rw [hm]; simp⟩
    unfold mach.compute_nothrow_in_loop0_loop0; rw [loop.eq_1]
    have : ¬ i < nn := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_in_loop0_loop0.body, iteF this]
    simp
  | succ m ih =>
    intro i nt ch hm hi hnt
    unfold mach.compute_nothrow_in_loop0_loop0; rw [loop.eq_1]
    have hlt : i.val < fns.length := by omega
    obtain ⟨i1, hi1, hi1v⟩ := usucc i (by scalar_tac)
    have hc : i < nn := by scalar_tac
    have hr : List.range' i.val (fns.length - i.val)
        = i.val :: List.range' i1.val (fns.length - i1.val) := by
      rw [hi1v, show fns.length - i.val = (fns.length - (i.val + 1)) + 1 by omega]
      rfl
    dsimp only
    rw [mach.compute_nothrow_in_loop0_loop0.body, iteT hc, vidx _ _ (by omega)]
    simp only [bind_tc_eq, bind_ok]
    rw [hr, List.foldl_cons]
    have ih' := fun nt ch hnt => ih i1 nt ch (by omega) (by omega) hnt
    unfold mach.compute_nothrow_in_loop0_loop0 at ih'
    have hget : nt.val[i.val]? = some (nt.val[i.val]'(by omega)) :=
      List.getElem?_eq_getElem (show i.val < nt.val.length by omega)
    by_cases hb : nt.val[i.val]'(by omega) = true
    · rw [iteT hb]
      try simp only [bind_tc_eq, bind_ok]
      rw [hfunc i hlt, bind_ok]
      have hfn := function_nothrow_of_summary nn (alloc.vec.Vec.deref nt) _ (by rw [deref_val, hnt, hnn]) _ (hsum i.val hlt)
      rw [hfn, hnn]
      simp only [bind_ok, alloc.vec.Vec.deref]
      by_cases hf : fnOK fns.length nt.val (sums.getD i.val dflt) = true
      · have hf' := hf
        simp only [List.getD_eq_getElem?_getD] at hf'
        simp only [Slice.from_val, hf] at *
        rw [iteT (by simp [hf])]
        simp only [bind_ok, hi1]
        obtain ⟨w, ch', hw, he⟩ := ih' nt ch hnt
        refine ⟨w, ch', by simpa using hw, ?_⟩
        rw [he]; congr 1
        simp [roundStep, hget, hb, hf', hlen]
      · have hf' := hf
        simp only [List.getD_eq_getElem?_getD] at hf'
        simp only [Slice.from_val] at *
        rw [iteF (by simpa using hf), vidx_mut _ _ (by omega)]
        simp only [bind_ok, hi1]
        obtain ⟨w, ch', hw, he⟩ := ih' (alloc.vec.Vec.set nt i false) true (by simp [hnt])
        refine ⟨w, ch', by simpa using hw, ?_⟩
        rw [he]; congr 1
        simp [roundStep, hget, hb, hlen, hf', alloc.vec.Vec.set_val_eq]
    · rw [iteF hb]
      simp only [bind_ok, hi1]
      obtain ⟨w, ch', hw, he⟩ := ih' nt ch hnt
      refine ⟨w, ch', by simpa using hw, ?_⟩
      rw [he]; congr 1
      simp [roundStep, hget, hb]

theorem getD_set_self (l : List Bool) (i : Nat) : (l.set i false).getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set]
  split <;> simp

theorem getD_set_ne (l : List Bool) (i j : Nat) (h : j ≠ i) : (l.set i false).getD j false = l.getD j false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem Le.set (S T : List Bool) (i : Nat) (h : Le S T) (hi : S.getD i false = false) : Le S (T.set i false) := by
  intro j hj
  by_cases e : j = i
  · subst e; rw [hi] at hj; exact absurd hj (by simp)
  · rw [getD_set_ne _ _ _ e]; exact h j hj

theorem count_set_lt (l : List Bool) (i : Nat) (h : l.getD i false = true) :
    (l.set i false).count true < l.count true := by
  have hi : i < l.length := by
    by_contra hc; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ i)] at h
  have hl : l[i] = true := by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp_all
    | succ k =>
      simp only [List.set_cons_succ, List.count_cons]
      have := ih k (by simpa using h) (by simpa using hi) (by simpa using hl)
      omega

theorem count_set_le (l : List Bool) (i : Nat) : (l.set i false).count true ≤ l.count true := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => cases a <;> simp [List.count_cons]
    | succ k => simp only [List.set_cons_succ, List.count_cons]; have := ih k; omega

/-- Facts about one `compute_nothrow` round. -/
theorem round_facts (sums : List mach.NothrowSummary) :
    ∀ (l : List Nat) (nt : List Bool) (ch : Bool),
      let r := l.foldl (roundStep sums) (nt, ch)
      r.1.length = nt.length ∧
      (∀ S, Postfix sums S → Le S nt → Le S r.1) ∧
      (r.2 = false → ch = false ∧ r.1 = nt ∧
        ∀ i ∈ l, nt.getD i false = true → fnOK sums.length nt (sums.getD i dflt) = true) ∧
      (r.2 = true → ch = true ∨ r.1.count true < nt.count true) ∧
      r.1.count true ≤ nt.count true := by
  intro l
  induction l with
  | nil => intro nt ch; simp
  | cons i l ih =>
    intro nt ch
    simp only [List.foldl_cons]
    by_cases hc : (nt.getD i false && !fnOK sums.length nt (sums.getD i dflt)) = true
    · have hst : roundStep sums (nt, ch) i = (nt.set i false, true) := by unfold roundStep; rw [iteT hc]
      rw [hst]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (nt.set i false) true
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      refine ⟨by rw [h1]; simp, ?_, ?_, ?_, ?_⟩
      · intro S hS hle
        apply h2 S hS
        apply Le.set _ _ _ hle
        cases hSi : S.getD i false
        · rfl
        · exfalso
          by_cases hi : i < sums.length
          · have := fnOK_mono hle _ (hS.2 i hi hSi)
            rw [hc.2] at this; exact absurd this (by simp)
          · have : S.getD i false = false := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hS.1]; omega : S.length ≤ i)]
            rw [this] at hSi; exact absurd hSi (by simp)
      · intro h; have := (h3 h).1; simp at this
      · intro _; right
        have := count_set_lt nt i hc.1
        omega
      · have := count_set_lt nt i hc.1; omega
    · have hst : roundStep sums (nt, ch) i = (nt, ch) := by unfold roundStep; rw [iteF hc]
      rw [hst]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih nt ch
      refine ⟨h1, h2, ?_, h4, h5⟩
      intro h
      obtain ⟨e1, e2, e3⟩ := h3 h
      refine ⟨e1, e2, ?_⟩
      intro j hj hjt
      rcases List.mem_cons.1 hj with rfl | hj
      · simp only [Bool.and_eq_true, Bool.not_eq_true', not_and] at hc
        cases hh : fnOK sums.length nt (sums.getD j dflt)
        · exact absurd hh (hc hjt)
        · rfl
      · exact e3 j hj hjt

theorem count_le_length (l : List Bool) : l.count true ≤ l.length := List.count_le_length

theorem outer_loop {T : Type} (inst : mach.FuncTable T) (fs : T) (fns : List ssa.SsaFunction)
    (sums : List mach.NothrowSummary) (hlen : sums.length = fns.length)
    (hsum : ∀ i (h : i < fns.length), mach.nothrow_summary fns[i] = ok (sums.getD i dflt))
    (hfunc : ∀ (i : Usize) (h : i.val < fns.length), inst.func fs i = ok fns[i.val]) (nn : Usize)
    (hnn : nn.val = fns.length) (hsmall : fns.length < Usize.max) :
    ∀ m (rounds : Usize) (nt : alloc.vec.Vec Bool) (changed : Bool),
      fns.length + 1 - rounds.val = m →
      nt.val.length = fns.length →
      (∀ S, Postfix sums S → Le S nt.val) →
      (changed = false → Postfix sums nt.val) →
      (changed = true → nt.val.count true + rounds.val ≤ fns.length) →
      ∃ w, mach.compute_nothrow_in_loop0 inst fs nn nt changed rounds = ok w ∧ IsGfp sums w.val := by
  intro m
  induction m with
  | zero =>
    intro rounds nt changed hm hnt hle hpf hcnt
    cases changed with
    | false =>
      refine ⟨nt, ?_, hpf rfl, hle⟩
      unfold mach.compute_nothrow_in_loop0; rw [loop.eq_1]
      dsimp only
      rw [mach.compute_nothrow_in_loop0.body]
      simp
    | true =>
      have := hcnt rfl; omega
  | succ m ih =>
    intro rounds nt changed hm hnt hle hpf hcnt
    cases changed with
    | false =>
      refine ⟨nt, ?_, hpf rfl, hle⟩
      unfold mach.compute_nothrow_in_loop0; rw [loop.eq_1]
      dsimp only
      rw [mach.compute_nothrow_in_loop0.body]
      simp
    | true =>
      unfold mach.compute_nothrow_in_loop0; rw [loop.eq_1]
      dsimp only
      rw [mach.compute_nothrow_in_loop0.body]
      have hr : rounds ≤ nn := by scalar_tac
      obtain ⟨r1, hr1, hr1v⟩ := usucc rounds (by scalar_tac)
      obtain ⟨w, ch', hw, he⟩ := round_loop inst fs fns sums hlen hsum hfunc nn hnn _ 0#usize nt false rfl (by simp) hnt
      simp only [↓reduceIte, iteT hr, bind_tc_eq, hw, bind_ok, hr1]
      have ih' := ih r1 w ch' (by omega)
      unfold mach.compute_nothrow_in_loop0 at ih'
      dsimp only at ih'
      have hrange : List.range' (0#usize : Usize).val (fns.length - (0#usize : Usize).val)
          = List.range' 0 fns.length := by simp
      rw [hrange] at he
      obtain ⟨f1, f2, f3, f4, f5⟩ := round_facts sums (List.range' 0 fns.length) nt.val false
      rw [← he] at f1 f2 f3 f4 f5
      simp only at f1 f2 f3 f4 f5
      obtain ⟨w1, hw1, hg⟩ := ih' (by rw [f1, hnt]) (fun S hS => f2 S hS (hle S hS)) (by
          intro hc
          obtain ⟨-, e2, e3⟩ := f3 hc
          rw [e2]
          exact ⟨by rw [hnt, hlen], fun i hi hit => e3 i (by simp; omega) hit⟩) (by
          intro hc
          rcases f4 hc with h | h
          · simp at h
          · have := hcnt rfl; omega)
      simp only [uncurry_apply_pair, bind_ok]
      exact ⟨w1, hw1, hg⟩

theorem resize_ok {T} (inst : core.clone.Clone T) (v : alloc.vec.Vec T) (n : Usize) (x : T)
    (hc : inst.clone x = ok x) :
    ∃ w, alloc.vec.Vec.resize inst v n x = ok w ∧ w.val = v.val.resize n.val x :=
  (spec_iff_ok _ _).1 (alloc.vec.Vec.resize_spec inst v n x hc)

theorem getD_replicate_true (n i : Nat) (h : i < n) : (List.replicate n true).getD i false = true := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, h]

/-- **`compute_nothrow` computes the greatest fixpoint.** Given the per-function summaries
(`nothrow_summary` succeeds on every function), the extracted `compute_nothrow` terminates
and returns the greatest post-fixpoint of the exception-freedom functional. -/
theorem compute_nothrow_isGfp {T : Type} (inst : mach.FuncTable T) (fs : T) (fns : List ssa.SsaFunction)
    (sums : List mach.NothrowSummary) (hlen : sums.length = fns.length)
    (hsum : ∀ i (h : i < fns.length), mach.nothrow_summary fns[i] = ok (sums.getD i dflt))
    (nn : Usize) (hcount : inst.func_count fs = ok nn) (hnn : nn.val = fns.length)
    (hfunc : ∀ (i : Usize) (h : i.val < fns.length), inst.func fs i = ok fns[i.val])
    (hsmall : fns.length < Usize.max) :
    ∃ nt, mach.compute_nothrow_in inst fs = ok nt ∧ IsGfp sums nt.val := by
  unfold mach.compute_nothrow_in
  rw [hcount, bind_ok]
  obtain ⟨w, hw, hwv⟩ := resize_ok core.clone.CloneBool (alloc.vec.Vec.new Bool) nn true rfl
  simp only [hw, bind_tc_eq, bind_ok]
  have hwv' : w.val = List.replicate fns.length true := by
    rw [hwv, ← hnn]; simp [List.resize]
  apply outer_loop inst fs fns sums hlen hsum hfunc nn hnn hsmall _ 0#usize w true rfl
  · rw [hwv']; simp
  · intro S hS i hi
    have : i < fns.length := by
      by_contra hc
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hS.1, hlen]; omega : S.length ≤ i)] at hi
    rw [hwv']; exact getD_replicate_true _ _ this
  · intro h; simp at h
  · intro _; rw [hwv']; simp [List.count_replicate]

end BeamcCore.Opt.NothrowProofs
