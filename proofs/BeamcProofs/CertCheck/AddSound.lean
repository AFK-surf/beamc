import BeamcProofs.CertCheck.ArenaFacts
import BeamcProofs.CertCheck.SubstMemo

/-!
# `Arena::add`, the canonical affine sum (rule 5, the largest unknown): `flatten`

Over a valuation `ρ` of the arena's nodes that respects `Imm` / `Add` / `Sub` (`SumVal`, the part of
P1's `PathVal` that `add` reads): `flatten` turns a node into signed terms and a constant whose sum
is the node's word (`flatten_sound`).
-/

namespace BeamcProofs.CertCheck.AddSound

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok)
open BeamcProofs.CertCheck.ArenaFacts
open BeamcProofs.CertCheck.SubstMemo (vec_index_mut_ok)

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

variable (ρ : Nat → BitVec 64)

/-- The node equations `add` reads (part of P1's `PathVal`). -/
structure SumVal (ar : Arena) : Prop where
  imm : ∀ (i : Nat) (c : Std.U64), ar.nodes.val[i]? = some (.Imm c) → ρ i = c.bv
  add : ∀ (i : Nat) (a b : Std.U32), ar.nodes.val[i]? = some (.Add a b) → ρ i = ρ a.val + ρ b.val
  sub : ∀ (i : Nat) (a b : Std.U32), ar.nodes.val[i]? = some (.Sub a b) → ρ i = ρ a.val - ρ b.val

/-- A signed word. -/
def sgn (s : Bool) (w : BitVec 64) : BitVec 64 := if s then -w else w

/-- The sum of signed terms. -/
def sumT (ts : List (Std.U32 × Bool)) : BitVec 64 := (ts.map fun p => sgn p.2 (ρ p.1.val)).sum

theorem sumT_append (ts us : List (Std.U32 × Bool)) : sumT ρ (ts ++ us) = sumT ρ ts + sumT ρ us := by
  simp [sumT, List.map_append, List.sum_append]

theorem sumT_single (a : Std.U32) (s : Bool) : sumT ρ [(a, s)] = sgn s (ρ a.val) := by
  simp [sumT]

/-- The flatten postcondition. -/
def FlatPost (ar : Arena) (id : Std.U32) (sign : Bool) (terms : alloc.vec.Vec (Std.U32 × Bool))
    (k : Std.U64) (out : Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.U64) : Prop :=
  SumVal ρ ar → out.1 = true →
    sumT ρ out.2.1.val + out.2.2.bv = sumT ρ terms.val + k.bv + sgn sign (ρ id.val)

variable {ρ}

theorem push_case {ar : Arena} {id : Std.U32} {sign : Bool} {terms t1 : alloc.vec.Vec (Std.U32 × Bool)}
    {k : Std.U64} {out : Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.U64}
    (run : (ok (true, t1, k) : Result _) = ok out) (ht1 : alloc.vec.Vec.push terms (id, sign) = ok t1) :
    FlatPost ρ ar id sign terms k out := by
  intro _ _
  have e := Result.ok_injective run
  subst e
  show sumT ρ t1.val + k.bv = sumT ρ terms.val + k.bv + sgn sign (ρ id.val)
  rw [push_ok _ _ _ ht1, sumT_append, sumT_single]
  abel

unseal Result in
/-- **`flatten` is sound**: on success the terms and constant sum to the node's signed word. -/
theorem flatten_sound (ar : Arena) : ∀ (id : Std.U32) (sign : Bool)
    (terms : alloc.vec.Vec (Std.U32 × Bool)) (k : Std.U64) out,
    ssa_sym.sym.Arena.flatten ar id sign terms k = ok out → FlatPost ρ ar id sign terms k out := by
  refine ssa_sym.sym.Arena.flatten.fixpoint_induct ar
    (fun f => ∀ id sign terms k out, f id sign terms k = ok out →
      FlatPost ρ ar id sign terms k out) ?_ ?_
  · apply Lean.Order.admissible_pi; intro id
    apply Lean.Order.admissible_pi; intro sign
    apply Lean.Order.admissible_pi; intro terms
    apply Lean.Order.admissible_pi; intro k
    apply Lean.Order.admissible_pi; intro out
    apply Lean.Order.admissible_apply (fun _ (g : Bool → alloc.vec.Vec (Std.U32 × Bool) →
      Std.U64 → Result (Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.U64)) =>
      g sign terms k = ok out → FlatPost ρ ar id sign terms k out) id
    apply Lean.Order.admissible_apply (fun _ (g : alloc.vec.Vec (Std.U32 × Bool) →
      Std.U64 → Result (Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.U64)) =>
      g terms k = ok out → FlatPost ρ ar id sign terms k out) sign
    apply Lean.Order.admissible_apply (fun _ (g : Std.U64 →
      Result (Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.U64)) =>
      g k = ok out → FlatPost ρ ar id sign terms k out) terms
    apply Lean.Order.admissible_apply
      (fun _ (r : Result (Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.U64)) =>
        r = ok out → FlatPost ρ ar id sign terms k out) k
    intro chain hchain hyp run
    exact hyp _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hchain run) rfl
  · intro f fHeld id sign terms k out run hv hout
    dsimp only at run
    split at run
    · okc run; simp at hout
    · obtain ⟨n, hn, run⟩ := (bind_eq_ok _ _ _).mp run
      have hn' := get_ok hn
      cases n
      case Imm c =>
        rw [hv.imm _ _ hn']
        replace run : (if sign then (do
            let k1 ← lift (core.num.U64.wrapping_sub k c)
            ok (true, terms, k1)) else (do
            let k1 ← lift (core.num.U64.wrapping_add k c)
            ok (true, terms, k1))) = ok out := run
        split at run
        · rename_i hs
          obtain ⟨k1, hk1, run⟩ := (bind_eq_ok _ _ _).mp run
          okc run
          have e := Result.ok_injective hk1
          subst e
          simp [sgn, hs, BitVec.sub_eq_add_neg, add_assoc]
        · rename_i hs
          obtain ⟨k1, hk1, run⟩ := (bind_eq_ok _ _ _).mp run
          okc run
          have e := Result.ok_injective hk1
          subst e
          simp [sgn, hs, add_assoc]
      case Add a b =>
        rw [hv.add _ _ _ hn']
        obtain ⟨⟨b1, t1, k1⟩, h1, run⟩ := (bind_eq_ok _ _ _).mp run
        cases b1
        · okc run; simp at hout
        · have i1 := fHeld _ _ _ _ _ h1 hv rfl
          have i2 := fHeld _ _ _ _ _ run hv hout
          simp only at i1 i2
          try dsimp only
          rw [i2, i1]
          cases sign <;> simp [sgn] <;> abel
      case Sub a b =>
        rw [hv.sub _ _ _ hn']
        obtain ⟨⟨b1, t1, k1⟩, h1, run⟩ := (bind_eq_ok _ _ _).mp run
        cases b1
        · okc run; simp at hout
        · have i1 := fHeld _ _ _ _ _ h1 hv rfl
          have i2 := fHeld _ _ _ _ _ run hv hout
          simp only at i1 i2
          try dsimp only
          rw [i2, i1]
          cases sign <;> simp [sgn] <;> abel
      -- the leaf cases: push `(id, sign)`
      all_goals
        obtain ⟨t1, ht1, run⟩ := (bind_eq_ok _ _ _).mp run
        exact push_case run ht1 hv hout

/-! ## `rebuild`: cancellation and insertion sort keep the sum -/

theorem none_val : ssa_sym.sym.NONE.val = 4294967295 := by
  simp [ssa_sym.sym.NONE, core.num.U32.MAX, U32.rMax]

variable (ρ) in
/-- A term's word; a cancelled slot (`NONE`) counts 0. -/
def tv (p : Std.U32 × Bool) : BitVec 64 := if p.1 = ssa_sym.sym.NONE then 0 else sgn p.2 (ρ p.1.val)

variable (ρ) in
/-- The sum of the live terms. -/
def sumL (ts : List (Std.U32 × Bool)) : BitVec 64 := (ts.map (tv ρ)).sum

theorem map_set_sum {α} (f : α → BitVec 64) (l : List α) (j : Nat) (y : α) (hj : j < l.length) :
    ((l.set j y).map f).sum = (l.map f).sum - f l[j] + f y := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp; abel
    | succ j =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      rw [ih j (by simpa using hj)]
      abel

theorem sumL_set (l : List (Std.U32 × Bool)) (j : Nat) (y : Std.U32 × Bool) (hj : j < l.length) :
    sumL ρ (l.set j y) = sumL ρ l - tv ρ l[j] + tv ρ y := map_set_sum _ _ _ _ hj

theorem tv_none (b : Bool) : tv ρ (ssa_sym.sym.NONE, b) = 0 := by simp [tv]

theorem tv_cancel {x y : Std.U32 × Bool} (hid : x.1 = y.1) (hs : x.2 ≠ y.2) : tv ρ x + tv ρ y = 0 := by
  obtain ⟨a, s⟩ := x
  obtain ⟨b, t⟩ := y
  simp only at hid hs
  subst hid
  unfold tv
  split
  · simp
  · cases s <;> cases t <;> simp_all [sgn]

theorem sumL_append (ts us : List (Std.U32 × Bool)) : sumL ρ (ts ++ us) = sumL ρ ts + sumL ρ us := by
  simp [sumL, List.map_append, List.sum_append]

/-- The cancellation inner loop keeps the sum (`i < j`). -/
theorem cancel_inner {i : Std.Usize} {terms : alloc.vec.Vec (Std.U32 × Bool)} {j : Std.Usize}
    {out : alloc.vec.Vec (Std.U32 × Bool)} (hij : i.val < j.val)
    (h : ssa_sym.sym.Arena.rebuild_loop0_loop0 terms i j false = ok out) :
    sumL ρ out.val = sumL ρ terms.val := by
  unfold ssa_sym.sym.Arena.rebuild_loop0_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : alloc.vec.Vec (Std.U32 × Bool) × Std.Usize × Bool) =>
      sumL ρ x.1.val = sumL ρ terms.val ∧ i.val < x.2.1.val)
    (fun r => sumL ρ r.val = sumL ρ terms.val) ?_ ?_ _ _ ⟨rfl, hij⟩ h
  · rintro ⟨t, jj, c⟩ x' ⟨hs, hlt⟩ step
    simp only at hs hlt
    unfold ssa_sym.sym.Arena.rebuild_loop0_loop0.body at step
    try dsimp only at step
    split at step
    · split at step
      · okc step
      · obtain ⟨⟨i2, b⟩, h2, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨i3, b1⟩, h3, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hj2, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h2
        obtain ⟨hi3, e3⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h3
        obtain ⟨⟨t1, c1⟩, hbr, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j1, hj1, step⟩ := (bind_eq_ok _ _ _).mp step
        have hj1v := BeamcProofs.Ssa.add1_ok _ _ hj1
        okc step
        refine ⟨?_, by simp only; omega⟩
        simp only
        rw [← hs]
        replace hbr : (if i2 = i3 then
            (if (b != b1) = true then (do
              let (_, index_mut_back) ← alloc.vec.Vec.index_mut
                (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) t jj
              let terms2 := index_mut_back (ssa_sym.sym.NONE, false)
              let (_, index_mut_back1) ← alloc.vec.Vec.index_mut
                (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) terms2 i
              let terms3 := index_mut_back1 (ssa_sym.sym.NONE, false)
              ok (terms3, true))
            else ok (t, c))
          else ok (t, c)) = ok (t1, c1) := hbr
        split at hbr
        · rename_i hid
          split at hbr
          · rename_i hb
            obtain ⟨⟨_, bk⟩, hbk, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
            obtain ⟨⟨_, bk1⟩, hbk1, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
            have e := Result.ok_injective hbr
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            obtain ⟨-, hset⟩ := vec_index_mut_ok hbk
            obtain ⟨hilen, hset1⟩ := vec_index_mut_ok hbk1
            have hilen' : i.val < t.val.length := by
              have := hilen; rw [hset] at this; simpa using this
            rw [hset1, hset]
            rw [sumL_set _ _ _ (by simpa using hilen'), sumL_set _ _ _ hj2,
              List.getElem_set_ne (by omega)]
            simp only [tv_none]
            have hc : tv ρ t.val[jj.val] + tv ρ t.val[i.val] = 0 := by
              apply tv_cancel
              · rw [← e2, ← e3]; exact hid
              · rw [← e2, ← e3]; simpa using hb
            rw [show sumL ρ t.val - tv ρ t.val[jj.val] + 0 - tv ρ t.val[i.val] + 0 =
              sumL ρ t.val - (tv ρ t.val[jj.val] + tv ρ t.val[i.val]) by abel, hc]
            abel
          · have e := Result.ok_injective hbr
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            rfl
        · have e := Result.ok_injective hbr
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          rfl
    · okc step
  · rintro ⟨t, jj, c⟩ r ⟨hs, -⟩ step
    unfold ssa_sym.sym.Arena.rebuild_loop0_loop0.body at step
    try dsimp only at step
    split at step
    · split at step
      · okc step; exact hs
      · obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
    · okc step; exact hs

/-- The cancellation loop keeps the sum. -/
theorem cancel_sound {terms out : alloc.vec.Vec (Std.U32 × Bool)} {i : Std.Usize}
    (h : ssa_sym.sym.Arena.rebuild_loop0 terms i = ok out) : sumL ρ out.val = sumL ρ terms.val := by
  unfold ssa_sym.sym.Arena.rebuild_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : alloc.vec.Vec (Std.U32 × Bool) × Std.Usize) => sumL ρ x.1.val = sumL ρ terms.val)
    (fun r => sumL ρ r.val = sumL ρ terms.val) ?_ ?_ _ _ rfl h
  · rintro ⟨t, ii⟩ x' hs step
    unfold ssa_sym.sym.Arena.rebuild_loop0.body at step
    try dsimp only at step
    split at step
    · obtain ⟨j, hj, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      have hjv := BeamcProofs.Ssa.add1_ok _ _ hj
      simp only
      rw [cancel_inner (by omega) ht1]
      exact hs
    · okc step
  · rintro ⟨t, ii⟩ r hs step
    unfold ssa_sym.sym.Arena.rebuild_loop0.body at step
    try dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact hs

end BeamcProofs.CertCheck.AddSound
