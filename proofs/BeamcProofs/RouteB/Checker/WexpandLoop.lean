import BeamcProofs.CertCheck.SubstMemo

/-! # `wexpand`'s memoized walk (rule 9, B3)

`certcheck_word.wexpand` is the same memoized post-order walk as `certcheck_mach.subst`
(`CertCheck/SubstMemo.lean`, L1), with `certcheck_word.kids` / `row` in place of `children` /
`rebuild`, and no path state. This file restates L1's loop argument for it, over an abstract
per-entry invariant `Good` monotone along the arena's growth: an accepted `wexpand` returns a
result that is `Good` for the expanded node, provided every `row` step keeps `Good`
(`RowSound`). The semantic content is the per-row lemma (`WexpandRows.lean`).
-/

namespace BeamcProofs.RouteB.Cut.Wexpand

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok sidx_ok add1_ok)
open BeamcProofs.CertCheck.SubstMemo (insert_pair_mem)

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

/-- **`memo_get` returns only a stored entry.** -/
theorem memo_get_mem {memo : Slice (U32 × U32)} {x v : U32}
    (h : certcheck_word.memo_get memo x = ok v) (hv : v ≠ ssa_sym.sym.NONE) :
    (x, v) ∈ memo.val := by
  unfold certcheck_word.memo_get at h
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

/-- **`alive_leaf` returns the leaf or `NONE`** (WORD-ALIVE, #1818). -/
theorem alive_leaf_cases {alive : Slice U32} {n r : U32}
    (h : certcheck_word.alive_leaf alive n = ok r) : r = n ∨ r = ssa_sym.sym.NONE := by
  unfold certcheck_word.alive_leaf at h
  obtain ⟨found, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · okc h; exact Or.inl rfl
  · okc h; exact Or.inr rfl

/-- **`memo_put` adds exactly `(x, r)`.** -/
theorem memo_put_adds {memo memo' : alloc.vec.Vec (U32 × U32)} {x r : U32}
    (h : certcheck_word.memo_put memo x r = ok memo') :
    ∀ p ∈ memo'.val, p ∈ memo.val ∨ p = (x, r) := by
  unfold certcheck_word.memo_put at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  exact insert_pair_mem h

/-- What `row` reads through the memo is there: every non-`NONE` child of `top` is memoized. -/
def KidsDone (ar : Arena) (memo : Slice (U32 × U32)) (top : U32) : Prop :=
  ∀ kids, certcheck_word.kids ar top = ok kids →
    ∀ k (hk : k < kids.val.length), kids.val[k] ≠ ssa_sym.sym.NONE →
      ∃ v, certcheck_word.memo_get memo kids.val[k] = ok v ∧ v ≠ ssa_sym.sym.NONE

/-- The child loop's invariant: nothing pending so far means every non-`NONE` child before `k`
is memoized. -/
def KidsInv (memo : alloc.vec.Vec (U32 × U32)) (kids : Array U32 2#usize)
    (x : alloc.vec.Vec U32 × Usize × Bool × Usize) : Prop :=
  x.2.2.1 = false → ∀ j (hj : j < kids.val.length), j < x.2.2.2.val →
    kids.val[j] ≠ ssa_sym.sym.NONE →
    ∃ v, certcheck_word.memo_get (alloc.vec.Vec.deref memo) kids.val[j] = ok v ∧
      v ≠ ssa_sym.sym.NONE

theorem kids_step {memo : alloc.vec.Vec (U32 × U32)} {kids : Array U32 2#usize}
    (x x' : alloc.vec.Vec U32 × Usize × Bool × Usize) (inv : KidsInv memo kids x)
    (step : certcheck_word.wexpand_from_loop0_loop0.body memo kids x.1 x.2.1 x.2.2.1 x.2.2.2 =
      ok (cont x')) : KidsInv memo kids x' := by
  obtain ⟨s, l, p, k⟩ := x
  unfold certcheck_word.wexpand_from_loop0_loop0.body at step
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
    {kids : Array U32 2#usize} {stack' : alloc.vec.Vec U32} {len' : Usize}
    (h : certcheck_word.wexpand_from_loop0_loop0 memo stack len kids false 0#usize =
      ok (stack', len', false)) :
    ∀ k (hk : k < kids.val.length), kids.val[k] ≠ ssa_sym.sym.NONE →
      ∃ v, certcheck_word.memo_get (alloc.vec.Vec.deref memo) kids.val[k] = ok v ∧
        v ≠ ssa_sym.sym.NONE := by
  have hlen : kids.val.length = 2 := by simpa using kids.property
  have post := BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec U32 × Usize × Bool × Usize) =>
      certcheck_word.wexpand_from_loop0_loop0.body memo kids x.1 x.2.1 x.2.2.1 x.2.2.2)
    (KidsInv memo kids)
    (fun (y : alloc.vec.Vec U32 × Usize × Bool) => y.2.2 = false →
      ∀ j (hj : j < kids.val.length), kids.val[j] ≠ ssa_sym.sym.NONE →
        ∃ v, certcheck_word.memo_get (alloc.vec.Vec.deref memo) kids.val[j] = ok v ∧
          v ≠ ssa_sym.sym.NONE)
    (fun x x' inv step => kids_step x x' inv step)
    (by
      rintro ⟨s, l, p, k⟩ ⟨s', l', p'⟩ inv step
      unfold certcheck_word.wexpand_from_loop0_loop0.body at step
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
        have hk' : 2 ≤ k.val := by
          have : ¬ (k.val < 2) := by simpa [UScalar.lt_equiv] using hk
          omega
        exact inv hp j hj (by omega) hne)
  unfold certcheck_word.wexpand_from_loop0_loop0 at h
  exact post _ _ (by intro _ j _ hj; simp at hj) h rfl

/-- A copied slice has the slice's elements. -/
theorem to_vec_val {α} {s : Slice α} {v : alloc.vec.Vec α}
    (h : alloc.slice.Slice.to_vec (BuiltinClone α) s = ok v) : v.val = s.val := by
  have sp := alloc.slice.Slice.to_vec_spec (BuiltinClone α) s (fun _ _ => rfl)
  rw [h] at sp
  exact (congrArg Slice.val ((Aeneas.Std.WP.spec_ok v).mp sp)).symm

/-- **`wexpand` is `wexpand_from` with nothing seeded.** -/
theorem wexpand_eq {ar ar' : Arena} {lits : certcheck_word.Lits} {alive : Slice U32} {n ep r : U32} {work work' : U64}
    (h : certcheck_word.wexpand ar lits alive n ep work = ok (r, ar', work')) :
    ∃ s : Slice (U32 × U32), s.val = [] ∧
      certcheck_word.wexpand_from ar lits alive s n ep work = ok (r, ar', work') := by
  unfold certcheck_word.wexpand at h
  obtain ⟨s, hs, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [lift] at hs
  have e := Result.ok_injective hs
  exact ⟨s, by rw [← e]; rfl, h⟩

/-! ## The outer loop, over an abstract per-entry invariant -/

section Outer

variable (lits : certcheck_word.Lits) (alive : Slice U32) (epoch : U32) (Good : Arena → U32 → U32 → Prop)

/-- The arena only grows (the prefix and the sticky overflow flag). -/
def Grows (ar ar' : Arena) : Prop :=
  ar.nodes.val <+: ar'.nodes.val ∧ (ar.overflow = true → ar'.overflow = true)

theorem Grows.refl (ar : Arena) : Grows ar ar := ⟨List.prefix_refl _, id⟩

theorem Grows.trans {a b c : Arena} (h1 : Grows a b) (h2 : Grows b c) : Grows a c :=
  ⟨h1.1.trans h2.1, fun o => h2.2 (h1.2 o)⟩

/-- The per-node `row` lemma, the semantic content: `row` grows the arena; with every memo entry
`Good` and every child memoized, a non-`NONE` result is `Good` for `top`. -/
def RowSound : Prop :=
  ∀ ar (memo : Slice (U32 × U32)) top r ar',
    certcheck_word.row ar lits alive memo top epoch = ok (r, ar') →
    Grows ar ar' ∧
      (r ≠ ssa_sym.sym.NONE → (∀ p ∈ memo.val, Good ar p.1 p.2) → KidsDone ar memo top →
        Good ar' top r)

/-- The outer loop's invariant: the arena grew from the start, every memo entry is `Good` in the
current arena. -/
def OuterInv (start : Arena)
    (x : Arena × U64 × alloc.vec.Vec (U32 × U32) × alloc.vec.Vec U32 × Usize × Bool × Usize) :
    Prop :=
  Grows start x.1 ∧ ∀ p ∈ x.2.2.1.val, Good x.1 p.1 p.2

variable {lits alive epoch Good}

theorem outer_step (mono : ∀ ar ar' x r, Grows ar ar' → Good ar x r → Good ar' x r)
    (reb : RowSound lits alive epoch Good) (start : Arena)
    (x x' : Arena × U64 × alloc.vec.Vec (U32 × U32) × alloc.vec.Vec U32 × Usize × Bool × Usize)
    (inv : OuterInv Good start x)
    (step : certcheck_word.wexpand_from_loop0.body lits alive epoch x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2.1 x.2.2.2.2.2.2 = ok (cont x')) :
    OuterInv Good start x' := by
  obtain ⟨ar, work, memo, stack, len, bad, visits⟩ := x
  obtain ⟨hstep, hgood⟩ := inv
  unfold certcheck_word.wexpand_from_loop0.body at step
  try dsimp only at step
  split at step
  · split at step
    · okc step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨top, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨vis1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨work1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · okc step; exact ⟨hstep, hgood⟩
      · obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · okc step; exact ⟨hstep, hgood⟩
        · obtain ⟨kids, hkids, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨stack1, len1, pending⟩, hloop, step⟩ := (bind_eq_ok _ _ _).mp step
          cases pending
          case true => okc step; exact ⟨hstep, hgood⟩
          case false =>
            have done := kids_done hloop
            obtain ⟨q, hreb, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨r, ar1⟩ := q
            obtain ⟨hmove, hres⟩ := reb _ _ _ _ _ hreb
            replace step : (if r = ssa_sym.sym.NONE then
                ok (cont (ar1, work1, memo, stack1, len1, true, vis1))
              else do
                let memo1 ← certcheck_word.memo_put memo top r
                let len2 ← len1 - 1#usize
                ok (cont (ar1, work1, memo1, stack1, len2, bad, vis1))) = ok (cont x') := step
            split at step
            · okc step
              exact ⟨hstep.trans hmove, fun p hp => mono _ _ _ _ hmove (hgood p hp)⟩
            · rename_i hrne
              obtain ⟨memo1, hput, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
              okc step
              refine ⟨hstep.trans hmove, fun p hp => ?_⟩
              rcases memo_put_adds hput p hp with old | rfl
              · exact mono _ _ _ _ hmove (hgood p old)
              · refine hres hrne (fun q hq => hgood q (by simpa using hq)) ?_
                intro kids' hkids' k hk hne
                rw [hkids] at hkids'
                okc hkids'
                exact done k hk hne
  · okc step

/-- **`wexpand_from` is sound for any per-entry invariant `row` maintains and its seed satisfies**: an accepted
expansion's result is `Good` for the node in the final arena, which grew from the first. -/
theorem wexpand_from_of (mono : ∀ ar ar' x r, Grows ar ar' → Good ar x r → Good ar' x r)
    (reb : RowSound lits alive epoch Good)
    {ar : Arena} {seed : Slice (U32 × U32)} (hseed : ∀ p ∈ seed.val, Good ar p.1 p.2) {n r : U32}
    {work work' : U64} {ar' : Arena}
    (h : certcheck_word.wexpand_from ar lits alive seed n epoch work = ok (r, ar', work')) :
    Grows ar ar' ∧ (r ≠ ssa_sym.sym.NONE → Good ar' n r) := by
  unfold certcheck_word.wexpand_from at h
  split at h
  · okc h; exact ⟨Grows.refl _, fun hr => absurd rfl hr⟩
  · obtain ⟨m0, hm0, h⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U32)) _ _ _).mp h
    have m0v : m0.val = seed.val := to_vec_val hm0
    obtain ⟨stack, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar1, work1, memo, bad⟩, hloop, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    have post := BeamcProofs.Opt.Escape.loop_success
      (fun (x : Arena × U64 × alloc.vec.Vec (U32 × U32) × alloc.vec.Vec U32 × Usize × Bool ×
          Usize) =>
        certcheck_word.wexpand_from_loop0.body lits alive epoch x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
          x.2.2.2.2.2.1 x.2.2.2.2.2.2)
      (OuterInv Good ar)
      (fun (y : Arena × U64 × alloc.vec.Vec (U32 × U32) × Bool) =>
        Grows ar y.1 ∧ ∀ p ∈ y.2.2.1.val, Good y.1 p.1 p.2)
      (fun x x' inv step => outer_step mono reb ar x x' inv step)
      (by
        rintro ⟨ar0, work0, memo0, stack0, len0, bad0, visits0⟩ y inv step
        unfold certcheck_word.wexpand_from_loop0.body at step
        try dsimp only at step
        split at step
        · split at step
          · okc step; exact inv
          · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨tp', -, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨v1', -, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨w1', -, step⟩ := (bind_eq_ok _ _ _).mp step
            split at step
            · okc step
            · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
              split at step
              · okc step
              · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨⟨st1', l1', pd⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
                cases pd
                case true => okc step
                case false =>
                  obtain ⟨⟨r', a1'⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
                  replace step : (if r' = ssa_sym.sym.NONE then
                      ok (cont (a1', w1', memo0, st1', l1', true, v1'))
                    else do
                      let memo1 ← certcheck_word.memo_put memo0 tp' r'
                      let len2 ← l1' - 1#usize
                      ok (cont (a1', w1', memo1, st1', len2, bad0, v1'))) = ok (done y) := step
                  split at step
                  · okc step
                  · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
                    obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
                    okc step
        · okc step; exact inv)
    unfold certcheck_word.wexpand_from_loop0 at hloop
    obtain ⟨hmove, hgood⟩ := post _ _ ⟨Grows.refl _, fun p hp => hseed p (by rw [← m0v]; exact hp)⟩ hloop
    cases bad
    case true => okc h; exact ⟨hmove, fun hr => absurd rfl hr⟩
    case false =>
      replace h : (if ar1.overflow = true then ok (ssa_sym.sym.NONE, ar1, work1) else do
          let i ← certcheck_word.memo_get (alloc.vec.Vec.deref memo) n
          ok (i, ar1, work1)) = ok (r, ar', work') := h
      split at h
      · okc h; exact ⟨hmove, fun hr => absurd rfl hr⟩
      · obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
        okc h
        exact ⟨hmove, fun hr => hgood _ (by simpa using memo_get_mem hi hr)⟩

/-- **`wexpand` is sound for any per-entry invariant `row` maintains** (`wexpand_from` with nothing seeded). -/
theorem wexpand_sound_of (mono : ∀ ar ar' x r, Grows ar ar' → Good ar x r → Good ar' x r)
    (reb : RowSound lits alive epoch Good)
    {ar : Arena} {n r : U32} {work work' : U64} {ar' : Arena}
    (h : certcheck_word.wexpand ar lits alive n epoch work = ok (r, ar', work')) :
    Grows ar ar' ∧ (r ≠ ssa_sym.sym.NONE → Good ar' n r) := by
  obtain ⟨s, es, h⟩ := wexpand_eq h
  exact wexpand_from_of mono reb (by rw [es]; simp) h

end Outer

end BeamcProofs.RouteB.Cut.Wexpand
