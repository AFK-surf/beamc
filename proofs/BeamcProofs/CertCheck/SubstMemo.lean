import BeamcCore.CertCheck.Funs
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Ssa.VerifyCommon

/-!
# Calibration sample: `certcheck_mach.subst`, the memoized rebuild (rule 5)

The loop part of `subst` (V2, widening calibration 12-13), stated over an abstract per-entry
invariant `Good`: every `(node, result)` pair the memo ever holds satisfies `Good`, so the result
of an accepted `subst` does. The semantic content (what `Good` is: `DenoteW` of the result against
the read leaves of the node) is the per-node `rebuild` lemma, a hypothesis here (`RebuildSound`).

What the loop needs and what it does not:
* `memo_get` only returns a stored entry (`memo_get_mem`): no sortedness of the memo is needed for
  soundness (a miss only makes the walk revisit a node);
* `memo_put` only adds `(x, r)` (`memo_put_adds`, through `insert_pair`'s shift loop);
* the inner child loop: when it reports nothing pending, every non-`NONE` child is memoized
  (`kids_done`), which is what `rebuild` reads through `m`;
* the arena and the path state change only through `rebuild` (`Step`, a preorder with `Good`
  monotone along it).
No termination argument: everything is from `= ok` (`loop_success`).
-/

namespace BeamcProofs.CertCheck.SubstMemo

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))
open BeamcProofs.Ssa (bind_eq_ok sidx_ok add1_ok)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena
abbrev MState := certcheck_mach.MState

/-- **`memo_get` returns only a stored entry.** -/
theorem memo_get_mem {memo : Slice (U32 × U32)} {x v : U32}
    (h : certcheck_mach.memo_get memo x = ok v) (hv : v ≠ ssa_sym.sym.NONE) :
    (x, v) ∈ memo.val := by
  unfold certcheck_mach.memo_get at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · obtain ⟨⟨a, b⟩, hidx, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hi, hab⟩ := sidx_ok _ _ _ hidx
    have mem : (a, b) ∈ memo.val := hab ▸ List.getElem_mem hi
    replace h : (if a = x then ok b else ok ssa_sym.sym.NONE) = ok v := h
    split at h
    · rename_i hax
      okc h
      rw [hax] at mem
      exact mem
    · okc h; exact absurd rfl hv
  · okc h; exact absurd rfl hv

theorem vec_push_ok {α} {v : alloc.vec.Vec α} {x : α} {w : alloc.vec.Vec α}
    (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  try try dsimp only at h
  split at h
  · rw [← Result.ok_injective h]; simp
  · simp at h

theorem vec_index_mut_ok {α} {v : alloc.vec.Vec α} {i : Usize} {p : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok p) :
    i.val < v.val.length ∧ ∀ y, (p.2 y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  have hx' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
    rw [alloc.vec.Vec.index_slice_index]; exact hx
  obtain ⟨hi, _⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx'
  refine ⟨hi, fun y => ?_⟩
  rw [← Result.ok_injective h]
  simp

/-- Every element of `l.set k a` is in `l` or is `a`. -/
theorem mem_set_or {α} {l : List α} {k : Nat} {a p : α} (h : p ∈ l.set k a) : p ∈ l ∨ p = a := by
  rcases List.mem_or_eq_of_mem_set h with m | e
  · exact Or.inl m
  · exact Or.inr e

/-- **`insert_pair` adds exactly `x`** (the push, the shifts copying existing elements, the final
store of `x`). -/
theorem insert_pair_mem {v w : alloc.vec.Vec (U32 × U32)} {i : Usize} {x : U32 × U32}
    (h : certcheck_word.insert_pair v i x = ok w) : ∀ p ∈ w.val, p ∈ v.val ∨ p = x := by
  unfold certcheck_word.insert_pair at h
  obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hv1' := vec_push_ok hv1
  obtain ⟨k, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v2, hv2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, back⟩, hback, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  okc h
  obtain ⟨-, hset⟩ := vec_index_mut_ok hback
  -- the shift loop keeps "every element is old or `x`"
  have shift := BeamcProofs.Opt.Escape.loop_success
    (fun (s : alloc.vec.Vec (U32 × U32) × Usize) => certcheck_word.insert_pair_loop.body i s.1 s.2)
    (fun s => ∀ p ∈ s.1.val, p ∈ v.val ∨ p = x)
    (fun (r : alloc.vec.Vec (U32 × U32)) => ∀ p ∈ r.val, p ∈ v.val ∨ p = x)
    (by
      rintro ⟨u, kk⟩ ⟨u', kk'⟩ inv step
      unfold certcheck_word.insert_pair_loop.body at step
      try dsimp only at step
      split at step
      · obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨prev, hprev, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, bk⟩, hbk, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, -⟩ := e
        obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hprev
        obtain ⟨-, hs⟩ := vec_index_mut_ok hbk
        intro p hp
        simp only at hp
        rw [hs] at hp
        rcases mem_set_or hp with m | e
        · exact inv p m
        · subst e; exact inv _ (List.getElem_mem hlt)
      · okc step)
    (by
      rintro ⟨u, kk⟩ r inv step
      unfold certcheck_word.insert_pair_loop.body at step
      try dsimp only at step
      split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
      · simp only [Result.ok.injEq, ControlFlow.done.injEq] at step
        subst step
        exact inv)
  unfold certcheck_word.insert_pair_loop at hv2
  have h2 := shift _ _ (by
      intro p hp
      rw [hv1'] at hp
      rcases List.mem_append.mp hp with m | m
      · exact Or.inl m
      · exact Or.inr (List.mem_singleton.mp m)) hv2
  intro p hp
  rw [hset] at hp
  rcases mem_set_or hp with m | e
  · exact h2 p m
  · exact Or.inr e

/-- **`memo_put` adds exactly `(x, r)`.** -/
theorem memo_put_adds {memo memo' : alloc.vec.Vec (U32 × U32)} {x r : U32}
    (h : certcheck_mach.memo_put memo x r = ok memo') :
    ∀ p ∈ memo'.val, p ∈ memo.val ∨ p = (x, r) := by
  unfold certcheck_mach.memo_put at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  exact insert_pair_mem h

/-- What `rebuild` reads through `m` is there: every non-`NONE` child of `top` is memoized. -/
def KidsDone (ar : Arena) (memo : Slice (U32 × U32)) (top : U32) : Prop :=
  ∀ n kids, ssa_sym.sym.Arena.get ar top = ok n →
    certcheck_mach.children n = ok kids →
    ∀ k (hk : k < kids.val.length), kids.val[k] ≠ ssa_sym.sym.NONE →
      ∃ v, certcheck_mach.memo_get memo kids.val[k] = ok v ∧ v ≠ ssa_sym.sym.NONE

/-- The child loop's invariant: nothing pending so far means every non-`NONE` child before `k`
is memoized. -/
def KidsInv (memo : alloc.vec.Vec (U32 × U32)) (kids : Array U32 3#usize)
    (x : alloc.vec.Vec U32 × Usize × Bool × Usize) : Prop :=
  x.2.2.1 = false → ∀ j (hj : j < kids.val.length), j < x.2.2.2.val →
    kids.val[j] ≠ ssa_sym.sym.NONE →
    ∃ v, certcheck_mach.memo_get (alloc.vec.Vec.deref memo) kids.val[j] = ok v ∧
      v ≠ ssa_sym.sym.NONE

theorem kids_step {memo : alloc.vec.Vec (U32 × U32)} {kids : Array U32 3#usize}
    (x x' : alloc.vec.Vec U32 × Usize × Bool × Usize) (inv : KidsInv memo kids x)
    (step : certcheck_mach.subst_loop0_loop0.body memo kids x.1 x.2.1 x.2.2.1 x.2.2.2 =
      ok (cont x')) : KidsInv memo kids x' := by
  obtain ⟨s, l, p, k⟩ := x
  unfold certcheck_mach.subst_loop0_loop0.body at step
  try dsimp only at step
  split at step
  · obtain ⟨c, hc, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨⟨s2, l2, p2⟩, hbr, step⟩ := (bind_eq_ok _ _ _).mp step
    try dsimp only at step
    obtain ⟨k1, hk1, step⟩ := (bind_eq_ok _ _ _).mp step
    okc step
    have hk1v := add1_ok _ _ hk1
    have hcval : ∃ hk : k.val < kids.val.length, c = kids.val[k.val] := by
      unfold Array.index_usize at hc
      split at hc
      · okc hc
      · rename_i y hy
        okc hc
        rw [Array.getElem?_Usize_eq] at hy
        exact ⟨(List.getElem?_eq_some_iff.mp hy).1, ((List.getElem?_eq_some_iff.mp hy).2).symm⟩
    obtain ⟨hkk, rfl⟩ := hcval
    intro hp2 j hj hjk hne
    simp only at hp2 hjk
    rw [hk1v] at hjk
    split at hbr
    · rename_i hcne
      obtain ⟨i, hi, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
      try dsimp only at hbr
      split at hbr
      · -- pending becomes `true`
        obtain ⟨_, _, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        obtain ⟨_, _, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        okc hbr
        cases hp2
      · rename_i hinone
        okc hbr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with lt | rfl
        · exact inv hp2 j hj lt hne
        · exact ⟨i, hi, hinone⟩
    · rename_i hcnone
      okc hbr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with lt | rfl
      · exact inv hp2 j hj lt hne
      · exact absurd (UScalar.eq_of_val_eq (by simpa using hcnone)) hne
  · okc step

/-- **The child loop**: started with nothing pending, if it ends with nothing pending then every
non-`NONE` child was found in the memo. -/
theorem kids_done {memo : alloc.vec.Vec (U32 × U32)} {stack : alloc.vec.Vec U32} {len : Usize}
    {kids : Array U32 3#usize} {stack' : alloc.vec.Vec U32} {len' : Usize}
    (h : certcheck_mach.subst_loop0_loop0 memo stack len kids false 0#usize =
      ok (stack', len', false)) :
    ∀ k (hk : k < kids.val.length), kids.val[k] ≠ ssa_sym.sym.NONE →
      ∃ v, certcheck_mach.memo_get (alloc.vec.Vec.deref memo) kids.val[k] = ok v ∧
        v ≠ ssa_sym.sym.NONE := by
  have hlen : kids.val.length = 3 := by simpa using kids.property
  have post := BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec U32 × Usize × Bool × Usize) =>
      certcheck_mach.subst_loop0_loop0.body memo kids x.1 x.2.1 x.2.2.1 x.2.2.2)
    (KidsInv memo kids)
    (fun (y : alloc.vec.Vec U32 × Usize × Bool) => y.2.2 = false →
      ∀ j (hj : j < kids.val.length), kids.val[j] ≠ ssa_sym.sym.NONE →
        ∃ v, certcheck_mach.memo_get (alloc.vec.Vec.deref memo) kids.val[j] = ok v ∧
          v ≠ ssa_sym.sym.NONE)
    (fun x x' inv step => kids_step x x' inv step)
    (by
      rintro ⟨s, l, p, k⟩ ⟨s', l', p'⟩ inv step
      unfold certcheck_mach.subst_loop0_loop0.body at step
      try dsimp only at step
      split at step
      · obtain ⟨c, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        try dsimp only at step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
      · rename_i hk
        okc step
        dsimp only [KidsInv] at inv
        intro hp j hj hne
        have hk' : 3 ≤ k.val := by
          have : ¬ (k.val < 3) := by simpa [UScalar.lt_equiv] using hk
          omega
        exact inv hp j hj (by omega) hne)
  unfold certcheck_mach.subst_loop0_loop0 at h
  exact post _ _ (by intro _ j _ hj; simp at hj) h rfl

/-! ## The outer loop, over an abstract per-entry invariant -/

section Outer

variable (Good : Arena → MState → U32 → U32 → Prop)
  (Step : Arena × MState → Arena × MState → Prop)

/-- The per-node `rebuild` lemma, the semantic content: `rebuild` moves along `Step`; with every
memo entry `Good` and every child memoized, a non-`NONE` result is `Good` for `top`. -/
def RebuildSound : Prop :=
  ∀ ar st (memo : Slice (U32 × U32)) top r ar' st',
    certcheck_mach.rebuild ar st memo top = ok (r, ar', st') →
    Step (ar, st) (ar', st') ∧
      (r ≠ ssa_sym.sym.NONE → (∀ p ∈ memo.val, Good ar st p.1 p.2) → KidsDone ar memo top →
        Good ar' st' top r)

/-- The outer loop's invariant: the state moved along `Step` from the start, every memo entry is
`Good` in the current state. -/
def OuterInv (start : Arena × MState)
    (x : Arena × MState × alloc.vec.Vec (U32 × U32) × alloc.vec.Vec U32 × Usize × Bool × Usize) :
    Prop :=
  Step start (x.1, x.2.1) ∧ ∀ p ∈ x.2.2.1.val, Good x.1 x.2.1 p.1 p.2

variable {Good Step}

theorem outer_step (refl : ∀ a, Step a a) (trans : ∀ a b c, Step a b → Step b c → Step a c)
    (mono : ∀ ar st ar' st' x r, Step (ar, st) (ar', st') → Good ar st x r → Good ar' st' x r)
    (reb : RebuildSound Good Step) (start : Arena × MState)
    (x x' : Arena × MState × alloc.vec.Vec (U32 × U32) × alloc.vec.Vec U32 × Usize × Bool × Usize)
    (inv : OuterInv Good Step start x)
    (step : certcheck_mach.subst_loop0.body x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2.1 x.2.2.2.2.2.2 = ok (cont x')) :
    OuterInv Good Step start x' := by
  obtain ⟨ar, st, memo, stack, len, bad, visits⟩ := x
  obtain ⟨hstep, hgood⟩ := inv
  unfold certcheck_mach.subst_loop0.body at step
  try dsimp only at step
  split at step
  · split at step
    · okc step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨top, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨vis1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · okc step; exact ⟨hstep, hgood⟩
      · obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · okc step; exact ⟨hstep, hgood⟩
        · obtain ⟨n, hn, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨kids, hkids, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨stack1, len1, pending⟩, hloop, step⟩ := (bind_eq_ok _ _ _).mp step
          cases pending
          case true => okc step; exact ⟨hstep, hgood⟩
          case false =>
            have done := kids_done hloop
            obtain ⟨q, hreb, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨r, ar1, st1⟩ := q
            obtain ⟨hmove, hres⟩ := reb _ _ _ _ _ _ _ hreb
            replace step : (if r = ssa_sym.sym.NONE then
                ok (cont (ar1, st1, memo, stack1, len1, true, vis1))
              else do
                let memo1 ← certcheck_mach.memo_put memo top r
                let len2 ← len1 - 1#usize
                ok (cont (ar1, st1, memo1, stack1, len2, bad, vis1))) = ok (cont x') := step
            split at step
            · okc step
              exact ⟨trans _ _ _ hstep hmove,
                fun p hp => mono _ _ _ _ _ _ hmove (hgood p hp)⟩
            · rename_i hrne
              obtain ⟨memo1, hput, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
              okc step
              refine ⟨trans _ _ _ hstep hmove, fun p hp => ?_⟩
              rcases memo_put_adds hput p hp with old | rfl
              · exact mono _ _ _ _ _ _ hmove (hgood p old)
              · refine hres hrne (fun q hq => hgood q (by simpa using hq)) ?_
                intro n' kids' hn' hkids' k hk hne
                rw [hn] at hn'
                okc hn'
                rw [hkids] at hkids'
                okc hkids'
                exact done k hk hne
  · okc step

/-- **`subst` is sound for any per-entry invariant `rebuild` maintains**: an accepted
substitution's result is `Good` for the node in the final state, and the state moved along
`Step`. -/
theorem subst_sound (refl : ∀ a, Step a a) (trans : ∀ a b c, Step a b → Step b c → Step a c)
    (mono : ∀ ar st ar' st' x r, Step (ar, st) (ar', st') → Good ar st x r → Good ar' st' x r)
    (reb : RebuildSound Good Step)
    {ar : Arena} {st : MState} {n r : U32} {ar' : Arena} {st' : MState}
    (h : certcheck_mach.subst ar st n = ok (r, ar', st')) :
    Step (ar, st) (ar', st') ∧ (r ≠ ssa_sym.sym.NONE → Good ar' st' n r) := by
  unfold certcheck_mach.subst at h
  split at h
  · okc h; exact ⟨refl _, fun hr => absurd rfl hr⟩
  · obtain ⟨stack, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar1, st1, memo, bad⟩, hloop, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    have post := BeamcProofs.Opt.Escape.loop_success
      (fun (x : Arena × MState × alloc.vec.Vec (U32 × U32) × alloc.vec.Vec U32 × Usize × Bool ×
          Usize) =>
        certcheck_mach.subst_loop0.body x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
          x.2.2.2.2.2.2)
      (OuterInv Good Step (ar, st))
      (fun (y : Arena × MState × alloc.vec.Vec (U32 × U32) × Bool) =>
        Step (ar, st) (y.1, y.2.1) ∧ ∀ p ∈ y.2.2.1.val, Good y.1 y.2.1 p.1 p.2)
      (fun x x' inv step => outer_step refl trans mono reb (ar, st) x x' inv step)
      (by
        rintro ⟨ar0, st0, memo0, stack0, len0, bad0, visits0⟩ y inv step
        unfold certcheck_mach.subst_loop0.body at step
        try dsimp only at step
        split at step
        · split at step
          · okc step; exact inv
          · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨tp', -, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨v1', -, step⟩ := (bind_eq_ok _ _ _).mp step
            split at step
            · okc step
            · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
              split at step
              · okc step
              · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨⟨st1', l1', pd⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
                cases pd
                case true => okc step
                case false =>
                  obtain ⟨⟨r', a1', s1'⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
                  replace step : (if r' = ssa_sym.sym.NONE then
                      ok (cont (a1', s1', memo0, st1', l1', true, v1'))
                    else do
                      let memo1 ← certcheck_mach.memo_put memo0 tp' r'
                      let len2 ← l1' - 1#usize
                      ok (cont (a1', s1', memo1, st1', len2, bad0, v1'))) = ok (done y) := step
                  split at step
                  · okc step
                  · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
                    obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
                    okc step
        · okc step; exact inv)
    unfold certcheck_mach.subst_loop0 at hloop
    obtain ⟨hmove, hgood⟩ := post _ _ ⟨refl _, by simp⟩ hloop
    cases bad
    case true => okc h; exact ⟨hmove, fun hr => absurd rfl hr⟩
    case false =>
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      okc h
      exact ⟨hmove, fun hr => hgood _ (by simpa using memo_get_mem hi hr)⟩

end Outer

end BeamcProofs.CertCheck.SubstMemo
