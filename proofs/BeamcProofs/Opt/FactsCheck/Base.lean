/-
`facts::check_function`, part 1: closed forms of the primitives the check is built from
(`get`, `edge_arg_fact`, `edge_ok`, `params_ok`) and the induction principle for its
"marked" loops.
-/
import BeamcProofs.Opt.FactsSound
import BeamcProofs.Opt.Interf.Base

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.FactsCheckProofs
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bind_eq_ok bmem contains_eq vidx_ok sidx_ok add1_ok cast_usize loop_ind)

abbrev VF := witness.ValFact

/-! ## Marked loops

Every loop of `check_function` carries a flag `marked` that is set when an item fails and
never cleared. If the loop answers `false`, no item failed. -/

theorem mloop {S β} (body : S → Result (ControlFlow S β)) (idx : S → Nat) (mk : S → Bool)
    (res : β → Bool) (n : Nat) (P : Nat → Prop)
    (hdone : ∀ s y, body s = ok (done y) → res y = mk s ∧ n ≤ idx s)
    (hcont : ∀ s s', body s = ok (cont s') →
      idx s' = idx s + 1 ∧ idx s < n ∧ (mk s' = false → mk s = false ∧ P (idx s))) :
    ∀ s y, loop body s = ok y → res y = false → mk s = false ∧ ∀ j, idx s ≤ j → j < n → P j := by
  intro s
  induction h : n - idx s using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    intro y hl hr
    rw [loop.eq_1, bind_eq_ok] at hl
    obtain ⟨r, hr', hl⟩ := hl
    cases r with
    | done z =>
      simp at hl; subst hl
      obtain ⟨h1, h2⟩ := hdone s z hr'
      exact ⟨h1 ▸ hr, fun j hj hj' => absurd hj' (by omega)⟩
    | cont s' =>
      simp only at hl
      obtain ⟨h1, h2, h3⟩ := hcont s s' hr'
      obtain ⟨h4, h5⟩ := ih (n - idx s') (by omega) s' rfl y hl hr
      obtain ⟨h6, h7⟩ := h3 h4
      refine ⟨h6, fun j hj hj' => ?_⟩
      by_cases e : j = idx s
      · subst e; exact h7
      · exact h5 j (by omega) hj'

@[simp] theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, Slice.from_val]

theorem decide_len {α β} (a : alloc.vec.Vec α) (b : Slice β) (h : decide (a.len = b.len) = true) :
    a.val.length = b.val.length := by
  have := congrArg UScalar.val (of_decide_eq_true h); simpa using this

/-! ## `get` -/

/-- `get vals v`: the claimed fact of `v` (`Any` out of range). -/
def getP (vals : List VF) (v : ssa.ValId) : VF := vals.getD v.val .Any

theorem get_eq (s : Slice VF) (v : ssa.ValId) : opt.facts.get s v = ok (getP s.val v) := by
  unfold opt.facts.get getP
  simp only [lift, bind_ok, cast_usize]
  split
  · rename_i h
    have h' : (v : Std.U32).val < s.val.length := by simpa using h
    have := (InterfProofs.spec_iff_ok _ _).1 (Slice.index_usize_spec s (UScalar.cast .Usize v) (by simpa using h'))
    obtain ⟨x, hx, rfl⟩ := this
    rw [hx]; simp [List.getD, List.getElem?_eq_getElem h']
  · rename_i h
    have h' : s.val.length ≤ (v : Std.U32).val := by simp at h; omega
    simp [List.getD, List.getElem?_eq_none h']

/-! ## `edge_ok` and `params_ok` -/

/-- The fact an edge passes for argument `a` (refined by `r` when given). -/
def argFact (r : Option opt.facts.EdgeRefine) (vals : Slice VF) (a : ssa.ValId) : Result VF :=
  match r with
  | none => ok (getP vals.val a)
  | some rr => opt.facts.edge_arg_fact rr vals a

/-- `edge_ok`: the target exists, takes as many parameters as there are arguments, and
the fact passed for each argument is below the target parameter's claimed fact. -/
def EdgeOK (f : ssa.SsaFunction) (target : Nat) (args : List ssa.ValId)
    (r : Option opt.facts.EdgeRefine) (vals : Slice VF) : Prop :=
  ∃ blk, f.blocks.val[target]? = some blk ∧ blk.params.val.length = args.length ∧
    ∀ k (hk : k < args.length) (hp : k < blk.params.val.length),
      ∃ af, argFact r vals args[k] = ok af ∧
        FactsProofs.leqP af (getP vals.val blk.params.val[k]) = true

theorem edge_ok_true (f : ssa.SsaFunction) (target : Std.Usize) (args : Slice ssa.ValId)
    (r : Option opt.facts.EdgeRefine) (vals : Slice VF)
    (h : opt.facts.edge_ok f target args r vals = ok true) : EdgeOK f target.val args.val r vals := by
  unfold opt.facts.edge_ok at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hlt
    rw [bind_eq_ok] at h; obtain ⟨blk, hblk, h⟩ := h
    obtain ⟨hb, rfl⟩ := vidx_ok _ _ _ hblk
    refine ⟨_, List.getElem?_eq_getElem hb, ?_⟩
    have key := loop_ind _ (fun (z : Bool × Std.Usize) => args.val.length - z.2.val)
      (fun z => (z.1 = true → (f.blocks.val[target.val]).params.val.length = args.val.length) ∧
        (z.1 = true → ∀ k (hk : k < args.val.length) (hp : k < (f.blocks.val[target.val]).params.val.length),
          k < z.2.val → ∃ af, argFact r vals args.val[k] = ok af ∧
            FactsProofs.leqP af (getP vals.val (f.blocks.val[target.val]).params.val[k]) = true))
      (fun y => y = true → (f.blocks.val[target.val]).params.val.length = args.val.length ∧
        ∀ k (hk : k < args.val.length) (hp : k < (f.blocks.val[target.val]).params.val.length),
          ∃ af, argFact r vals args.val[k] = ok af ∧
            FactsProofs.leqP af (getP vals.val (f.blocks.val[target.val]).params.val[k]) = true)
      ?_ _ _ ⟨fun h1 => decide_len _ _ h1, fun _ k _ _ hk => by simp at hk⟩ h rfl
    · exact ⟨key.1, key.2⟩
    rintro ⟨ok1, k⟩ ⟨hi1, hi2⟩
    simp only at hi1 hi2
    constructor
    · intro y hy
      simp only [opt.facts.edge_ok_loop.body] at hy
      split at hy
      · rename_i hok
        split at hy
        · simp [bind_tc_eq, bind_eq_ok] at hy
        · rename_i hge; simp at hy; subst hy
          intro e
          exact ⟨hi1 e, fun j hj hp => hi2 e j hj hp (by simp at hge; omega)⟩
      · rename_i hok; simp at hy; subst hy; intro e; simp [e] at hok
    · intro x' hx'
      simp only [opt.facts.edge_ok_loop.body] at hx'
      split at hx'
      · rename_i hok
        split at hx'
        · rename_i hlt
          have hkl : k.val < args.val.length := by simpa using hlt
          rw [bind_eq_ok] at hx'; obtain ⟨af, haf, hx'⟩ := hx'
          have haf' : argFact r vals args.val[k.val] = ok af := by
            unfold argFact
            cases r with
            | none =>
              simp only [bind_tc_eq] at haf
              rw [bind_eq_ok] at haf; obtain ⟨vi, hvi, haf⟩ := haf
              obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hvi
              rw [get_eq] at haf; exact haf
            | some rr =>
              simp only [bind_tc_eq] at haf
              rw [bind_eq_ok] at haf; obtain ⟨vi, hvi, haf⟩ := haf
              obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hvi
              exact haf
          rw [bind_eq_ok] at hx'; obtain ⟨vp, hvp, hx'⟩ := hx'
          obtain ⟨hpl, rfl⟩ := vidx_ok _ _ _ hvp
          rw [get_eq, bind_ok, FactsProofs.leq_eq, bind_ok] at hx'
          rw [bind_eq_ok] at hx'; obtain ⟨ok2, hok2, hx'⟩ := hx'
          rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
          simp at hx'; subst hx'
          have hk1v := add1_ok _ _ hk1
          simp only
          refine ⟨⟨fun e => ?_, fun e j hj hp hjk => ?_⟩, by omega⟩
          · split at hok2 <;> simp at hok2 <;> subst hok2
            · exact hi1 (by simpa using hok)
            · simp at e
          · split at hok2 <;> simp at hok2 <;> subst hok2
            · rename_i hle
              by_cases ej : j = k.val
              · subst ej; exact ⟨af, haf', hle⟩
              · exact hi2 (by simpa using hok) j hj hp (by omega)
            · simp at e
        · simp at hx'
      · simp at hx'

/-- `params_ok`: the callee has an entry block taking as many parameters as there are
arguments, and each argument's fact is below the callee's claim for the parameter. -/
def ParamsOK (p : ssa.SsaProgram) (c : Nat) (args : List ssa.ValId) (vals : List VF)
    (facts : opt.facts.Facts) : Prop :=
  ∃ g blk, p.functions.val[c]? = some g ∧ g.blocks.val[0]? = some blk ∧
    blk.params.val.length = args.length ∧
    ∀ k (hk : k < args.length) (hp : k < blk.params.val.length),
      ∃ hc : c < facts.vals.val.length,
        FactsProofs.leqP (getP vals args[k]) (getP (facts.vals.val[c]).val blk.params.val[k]) = true

theorem facts_val_ok (facts : opt.facts.Facts) (c : Std.Usize) (v : ssa.ValId) (x : VF)
    (h : opt.facts.Facts.val facts c v = ok x) :
    ∃ hc : c.val < facts.vals.val.length, x = getP (facts.vals.val[c.val]).val v := by
  unfold opt.facts.Facts.val at h
  rw [bind_eq_ok] at h; obtain ⟨cv, hcv, h⟩ := h
  obtain ⟨hc, rfl⟩ := vidx_ok _ _ _ hcv
  rw [get_eq] at h; simp at h
  exact ⟨hc, by simpa using h.symm⟩

theorem params_ok_true (p : ssa.SsaProgram) (c : Std.Usize) (args : Slice ssa.ValId)
    (vals : Slice VF) (facts : opt.facts.Facts)
    (h : opt.facts.params_ok p c args vals facts = ok true) : ParamsOK p c.val args.val vals.val facts := by
  unfold opt.facts.params_ok at h
  rw [bind_eq_ok] at h; obtain ⟨g, hg, h⟩ := h
  obtain ⟨hgl, rfl⟩ := vidx_ok _ _ _ hg
  simp only [alloc.vec.Vec.is_empty, bind_ok] at h
  split at h
  · simp at h
  · rename_i hne
    rw [bind_eq_ok] at h; obtain ⟨blk, hblk, h⟩ := h
    obtain ⟨hb, rfl⟩ := vidx_ok _ _ _ hblk
    -- the loop
    have key := loop_ind _ (fun (z : Bool × Std.Usize) => args.val.length - z.2.val)
      (fun z => (z.1 = true → (p.functions.val[c.val].blocks.val[0]).params.val.length = args.val.length) ∧
        (z.1 = true → ∀ k (hk : k < args.val.length)
          (hp : k < (p.functions.val[c.val].blocks.val[0]).params.val.length), k < z.2.val →
          ∃ hc : c.val < facts.vals.val.length, FactsProofs.leqP (getP vals.val args.val[k])
            (getP (facts.vals.val[c.val]).val (p.functions.val[c.val].blocks.val[0]).params.val[k]) = true))
      (fun y => y = true → (p.functions.val[c.val].blocks.val[0]).params.val.length = args.val.length ∧
        ∀ k (hk : k < args.val.length)
          (hp : k < (p.functions.val[c.val].blocks.val[0]).params.val.length),
          ∃ hc : c.val < facts.vals.val.length, FactsProofs.leqP (getP vals.val args.val[k])
            (getP (facts.vals.val[c.val]).val (p.functions.val[c.val].blocks.val[0]).params.val[k]) = true)
      ?_ _ _ ⟨fun h1 => decide_len _ _ h1, fun _ k _ _ hk => by simp at hk⟩ h rfl
    · exact ⟨_, _, List.getElem?_eq_getElem hgl, List.getElem?_eq_getElem hb, key.1, key.2⟩
    rintro ⟨ok1, k⟩ ⟨hi1, hi2⟩
    simp only at hi1 hi2
    constructor
    · intro y hy
      simp only [opt.facts.params_ok_loop.body] at hy
      split at hy
      · rename_i hok
        split at hy
        · simp [bind_tc_eq, bind_eq_ok] at hy
        · rename_i hge; simp at hy; subst hy
          intro e
          exact ⟨hi1 e, fun j hj hp => hi2 e j hj hp (by simp at hge; omega)⟩
      · rename_i hok; simp at hy; subst hy; intro e; simp [e] at hok
    · intro x' hx'
      simp only [opt.facts.params_ok_loop.body] at hx'
      split at hx'
      · rename_i hok
        split at hx'
        · rename_i hlt
          rw [bind_eq_ok] at hx'; obtain ⟨vi, hvi, hx'⟩ := hx'
          obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hvi
          rw [get_eq, bind_ok] at hx'
          rw [bind_eq_ok] at hx'; obtain ⟨vp, hvp, hx'⟩ := hx'
          obtain ⟨hpl, rfl⟩ := vidx_ok _ _ _ hvp
          rw [bind_eq_ok] at hx'; obtain ⟨cf, hcf, hx'⟩ := hx'
          obtain ⟨hc, rfl⟩ := facts_val_ok _ _ _ _ hcf
          rw [FactsProofs.leq_eq, bind_ok] at hx'
          rw [bind_eq_ok] at hx'; obtain ⟨ok2, hok2, hx'⟩ := hx'
          rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
          simp at hx'; subst hx'
          have hk1v := add1_ok _ _ hk1
          simp only
          refine ⟨⟨fun e => ?_, fun e j hj hp hjk => ?_⟩, by omega⟩
          · split at hok2 <;> simp at hok2 <;> subst hok2
            · exact hi1 (by simpa using hok)
            · simp at e
          · split at hok2 <;> simp at hok2 <;> subst hok2
            · rename_i hle
              by_cases ej : j = k.val
              · subst ej; exact ⟨hc, hle⟩
              · exact hi2 (by simpa using hok) j hj hp (by omega)
            · simp at e
        · simp at hx'
      · simp at hx'

end BeamcCore.Opt.FactsCheckProofs
