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
open BeamcProofs.CertCheck.SubstMemo (vec_index_mut_ok mem_set_or)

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
  /-- No node id reaches `NONE` (`MAX_NODES` keeps the arena far below). -/
  small : ar.nodes.val.length ≤ 4294967295
  band : ∀ (i : Nat) (a b : Std.U32), ar.nodes.val[i]? = some (.And a b) → ρ i = ρ a.val &&& ρ b.val
  bor : ∀ (i : Nat) (a b : Std.U32), ar.nodes.val[i]? = some (.Or a b) → ρ i = ρ a.val ||| ρ b.val
  bxor : ∀ (i : Nat) (a b : Std.U32), ar.nodes.val[i]? = some (.Xor a b) → ρ i = ρ a.val ^^^ ρ b.val
  mul : ∀ (i : Nat) (a b : Std.U32), ar.nodes.val[i]? = some (.Mul a b) → ρ i = ρ a.val * ρ b.val

/-- A signed word. -/
def sgn (s : Bool) (w : BitVec 64) : BitVec 64 := if s then -w else w

variable {ρ}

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

theorem sumL_single (a : Std.U32) (s : Bool) (ha : a ≠ ssa_sym.sym.NONE) :
    sumL ρ [(a, s)] = sgn s (ρ a.val) := by
  simp [sumL, tv, ha]

variable (ρ)

/-- The flatten postcondition. -/
def FlatPost (ar : Arena) (id : Std.U32) (sign : Bool) (terms : alloc.vec.Vec (Std.U32 × Bool))
    (k : Std.U64) (out : Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.U64) : Prop :=
  SumVal ρ ar → out.1 = true →
    sumL ρ out.2.1.val + out.2.2.bv = sumL ρ terms.val + k.bv + sgn sign (ρ id.val)

variable {ρ}

/-- A node id of an arena with `SumVal` is not `NONE`. -/
theorem id_ne_none {ar : Arena} (hv : SumVal ρ ar) {id : Std.U32} {n : Node}
    (hn : ar.nodes.val[id.val]? = some n) : id ≠ ssa_sym.sym.NONE := by
  intro e
  have hlt := (List.getElem?_eq_some_iff.mp hn).1
  have := hv.small
  rw [e, none_val] at hlt
  omega

theorem push_case {ar : Arena} {id : Std.U32} {sign : Bool} {terms t1 : alloc.vec.Vec (Std.U32 × Bool)}
    {k : Std.U64} {out : Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.U64}
    (run : (ok (true, t1, k) : Result _) = ok out) (ht1 : alloc.vec.Vec.push terms (id, sign) = ok t1)
    (hid : id ≠ ssa_sym.sym.NONE) :
    FlatPost ρ ar id sign terms k out := by
  intro _ _
  have e := Result.ok_injective run
  subst e
  show sumL ρ t1.val + k.bv = sumL ρ terms.val + k.bv + sgn sign (ρ id.val)
  rw [push_ok _ _ _ ht1, sumL_append, sumL_single _ _ hid]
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
        exact push_case run ht1 (id_ne_none hv hn') hv hout

/-! ## `rebuild`: cancellation and insertion sort keep the sum -/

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

/-! ## `rebuild`: the insertion sort keeps the live sum -/

/-- What the sort keeps: the live sum, and no cancelled slot in `live`. -/
def SortInv (S : BitVec 64) (v : List (Std.U32 × Bool)) : Prop :=
  sumL ρ v = S ∧ ∀ x ∈ v, x.1 ≠ ssa_sym.sym.NONE

/-- Swapping two slots keeps `SortInv`. -/
theorem sortInv_swap {S : BitVec 64} {v : List (Std.U32 × Bool)} {i a : Nat} (hi : i < v.length)
    (ha : a < v.length) (hne : i ≠ a) (inv : SortInv (ρ := ρ) S v) :
    SortInv (ρ := ρ) S ((v.set i v[a]).set a v[i]) := by
  obtain ⟨hs, hm⟩ := inv
  refine ⟨?_, fun x hx => ?_⟩
  · rw [sumL_set _ _ _ (by simpa using ha), sumL_set _ _ _ hi, List.getElem_set_ne (by omega)]
    rw [← hs]; abel
  · rcases mem_set_or hx with h1 | h1
    · rcases mem_set_or h1 with h2 | h2
      · exact hm x h2
      · subst h2; exact hm _ (List.getElem_mem ha)
    · subst h1; exact hm _ (List.getElem_mem hi)

/-- One swap as the extracted body writes it: `t := v[i]`, store `v[a0]` at `i`, then `t` at `a0`. -/
theorem swap_ok {S : BitVec 64} {v : alloc.vec.Vec (Std.U32 × Bool)} {i a0 : Std.Usize}
    {t p x1 x2 : Std.U32 × Bool} {bk bk1 : (Std.U32 × Bool) → alloc.vec.Vec (Std.U32 × Bool)}
    (hia : i.val + 1 = a0.val) (hal : a0.val < v.val.length)
    (ht : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i = ok t)
    (hp : p = v.val[a0.val])
    (hb : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i =
      ok (x1, bk))
    (hb1 : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) (bk p) a0 =
      ok (x2, bk1))
    (iv : SortInv (ρ := ρ) S v.val) :
    SortInv (ρ := ρ) S (bk1 t).val ∧ (bk1 t).val.length = v.val.length := by
  obtain ⟨hil, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ht
  obtain ⟨-, hs⟩ := vec_index_mut_ok hb
  obtain ⟨-, hs1⟩ := vec_index_mut_ok hb1
  rw [hs1, hs, hp]
  exact ⟨sortInv_swap hil hal (by omega) iv, by simp⟩

/-- The insertion inner loop keeps `SortInv`. -/
theorem sort_inner {S : BitVec 64} {live out : alloc.vec.Vec (Std.U32 × Bool)} {a : Std.Usize}
    (inv : SortInv (ρ := ρ) S live.val) (hal : a.val < live.val.length)
    (h : ssa_sym.sym.Arena.rebuild_loop1_loop0 live a = ok out) : SortInv (ρ := ρ) S out.val := by
  unfold ssa_sym.sym.Arena.rebuild_loop1_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : alloc.vec.Vec (Std.U32 × Bool) × Std.Usize) =>
      SortInv (ρ := ρ) S x.1.val ∧ x.2.val < x.1.val.length)
    (fun r => SortInv (ρ := ρ) S r.val) ?_ ?_ _ _ ⟨inv, hal⟩ h
  · rintro ⟨v, a0⟩ x' ⟨iv, hl⟩ step
    simp only at iv hl
    unfold ssa_sym.sym.Arena.rebuild_loop1_loop0.body at step
    try dsimp only at step
    split at step
    · obtain ⟨i, hi, step⟩ := (bind_eq_ok _ _ _).mp step
      have hia : i.val + 1 = a0.val := by
        have := UScalar.sub_equiv a0 1#usize
        rw [hi] at this; simp at this; omega
      obtain ⟨⟨i1, u⟩, h1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨i2, b⟩, h2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨hal2, hp⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h2
      replace step : (if i1 > i2 then (do
            let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
            let (_, bk) ← alloc.vec.Vec.index_mut
              (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
            let (_, bk1) ← alloc.vec.Vec.index_mut
              (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) (bk (i2, b)) a0
            ok (cont (bk1 t, i)))
          else (do
            let (i3, _) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
            if i3 = i2 then (do
              let (_, b1) ← alloc.vec.Vec.index
                (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
              if b1 then ok (done v)
              else if b then (do
                let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
                let (_, bk) ← alloc.vec.Vec.index_mut
                  (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
                let (_, bk1) ← alloc.vec.Vec.index_mut
                  (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) (bk (i2, b)) a0
                ok (cont (bk1 t, i)))
              else ok (done v))
            else ok (done v))) = ok (cont x') := step
      have finish : ∀ (t x1 x2 : Std.U32 × Bool) (bk bk1 : (Std.U32 × Bool) → alloc.vec.Vec (Std.U32 × Bool)),
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i = ok t →
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i =
            ok (x1, bk) →
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) (bk (i2, b)) a0 =
            ok (x2, bk1) →
          SortInv (ρ := ρ) S (bk1 t).val ∧ i.val < (bk1 t).val.length := by
        intro t x1 x2 bk bk1 ht hb hb1
        obtain ⟨r1, r2⟩ := swap_ok hia hl ht hp hb hb1 iv
        exact ⟨r1, by rw [r2]; omega⟩
      split at step
      · obtain ⟨t, ht, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨x1, bk⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨x2, bk1⟩, hb1, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
        exact finish _ _ _ _ _ ht hb hb1
      · obtain ⟨⟨i3, u3⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        replace step : (if i3 = i2 then (do
              let (_, b1) ← alloc.vec.Vec.index
                (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
              if b1 then ok (done v)
              else if b then (do
                let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
                let (_, bk) ← alloc.vec.Vec.index_mut
                  (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
                let (_, bk1) ← alloc.vec.Vec.index_mut
                  (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) (bk (i2, b)) a0
                ok (cont (bk1 t, i)))
              else ok (done v))
            else ok (done v)) = ok (cont x') := step
        split at step
        · obtain ⟨⟨u4, b1⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
          replace step : (if b1 then ok (done v)
              else if b then (do
                let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
                let (_, bk) ← alloc.vec.Vec.index_mut
                  (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
                let (_, bk1) ← alloc.vec.Vec.index_mut
                  (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) (bk (i2, b)) a0
                ok (cont (bk1 t, i)))
              else ok (done v)) = ok (cont x') := step
          split at step
          · okc step
          · split at step
            · obtain ⟨t, ht, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨⟨x1, bk⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨⟨x2, bk1⟩, hb1, step⟩ := (bind_eq_ok _ _ _).mp step
              okc step
              exact finish _ _ _ _ _ ht hb hb1
            · okc step
        · okc step
    · okc step
  · -- every `done` returns the current vector
    rintro ⟨v, a0⟩ r ⟨iv, -⟩ step
    simp only at iv
    unfold ssa_sym.sym.Arena.rebuild_loop1_loop0.body at step
    try dsimp only at step
    split at step
    · obtain ⟨i, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨i1, u⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨i2, b⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      replace step : (if i1 > i2 then (do
            let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
            let (_, bk) ← alloc.vec.Vec.index_mut
              (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
            let (_, bk1) ← alloc.vec.Vec.index_mut
              (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) (bk (i2, b)) a0
            ok (cont (bk1 t, i)))
          else (do
            let (i3, _) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
            if i3 = i2 then (do
              let (_, b1) ← alloc.vec.Vec.index
                (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
              if b1 then ok (done v)
              else if b then (do
                let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
                let (_, bk) ← alloc.vec.Vec.index_mut
                  (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
                let (_, bk1) ← alloc.vec.Vec.index_mut
                  (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) (bk (i2, b)) a0
                ok (cont (bk1 t, i)))
              else ok (done v))
            else ok (done v))) = ok (done r) := step
      split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
      · obtain ⟨⟨i3, u3⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        replace step : (if i3 = i2 then (do
              let (_, b1) ← alloc.vec.Vec.index
                (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
              if b1 then ok (done v)
              else if b then (do
                let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
                let (_, bk) ← alloc.vec.Vec.index_mut
                  (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
                let (_, bk1) ← alloc.vec.Vec.index_mut
                  (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) (bk (i2, b)) a0
                ok (cont (bk1 t, i)))
              else ok (done v))
            else ok (done v)) = ok (done r) := step
        split at step
        · obtain ⟨⟨u4, b1⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
          replace step : (if b1 then ok (done v)
              else if b then (do
                let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
                let (_, bk) ← alloc.vec.Vec.index_mut
                  (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i
                let (_, bk1) ← alloc.vec.Vec.index_mut
                  (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) (bk (i2, b)) a0
                ok (cont (bk1 t, i)))
              else ok (done v)) = ok (done r) := step
          split at step
          · okc step; exact iv
          · split at step
            · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
              okc step
            · okc step; exact iv
        · okc step; exact iv
    · okc step; exact iv

theorem sumL_drop (l : List (Std.U32 × Bool)) (i : Nat) (hi : i < l.length) :
    sumL ρ (l.drop i) = tv ρ l[i] + sumL ρ (l.drop (i + 1)) := by
  unfold sumL
  rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]

/-- **The sort keeps the live sum**: `live` sums to the cancelled terms, without a cancelled slot. -/
theorem sort_sound {terms live out : alloc.vec.Vec (Std.U32 × Bool)}
    (h : ssa_sym.sym.Arena.rebuild_loop1 terms (alloc.vec.Vec.new (Std.U32 × Bool)) 0#usize = ok out) :
    SortInv (ρ := ρ) (sumL ρ terms.val) out.val := by
  unfold ssa_sym.sym.Arena.rebuild_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : alloc.vec.Vec (Std.U32 × Bool) × Std.Usize) =>
      sumL ρ x.1.val + sumL ρ (terms.val.drop x.2.val) = sumL ρ terms.val ∧
        (∀ y ∈ x.1.val, y.1 ≠ ssa_sym.sym.NONE) ∧ x.2.val ≤ terms.val.length)
    (fun r => SortInv (ρ := ρ) (sumL ρ terms.val) r.val) ?_ ?_ _ _
    ⟨by simp [sumL], by simp, by simp⟩ h
  · rintro ⟨lv, ii⟩ x' ⟨hs, hm, hle⟩ step
    simp only at hs hm hle
    unfold ssa_sym.sym.Arena.rebuild_loop1.body at step
    try dsimp only at step
    split at step
    · rename_i hlt
      have hlt' : ii.val < terms.val.length := by simpa using hlt
      obtain ⟨⟨i2, b⟩, h2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨h2b, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h2
      replace step : (if (i2 != ssa_sym.sym.NONE) = true then (do
            let live1 ← alloc.vec.Vec.push lv (i2, b)
            let live2 ← ssa_sym.sym.Arena.rebuild_loop1_loop0 live1 (alloc.vec.Vec.len lv)
            let i3 ← ii + 1#usize
            ok (cont (live2, i3)))
          else (do
            let i3 ← ii + 1#usize
            ok (cont (lv, i3)))) = ok (cont x') := step
      have hd := sumL_drop (ρ := ρ) terms.val ii.val hlt'
      rw [← e2] at hd
      split at step
      · rename_i hne
        have hne' : i2 ≠ ssa_sym.sym.NONE := by simpa using hne
        obtain ⟨live1, hl1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨live2, hl2, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
        have hi3v := BeamcProofs.Ssa.add1_ok _ _ hi3
        have hl1' := push_ok _ _ _ hl1
        have inv1 : SortInv (ρ := ρ) (sumL ρ live1.val) live1.val := by
          refine ⟨rfl, fun y hy => ?_⟩
          rw [hl1'] at hy
          rcases List.mem_append.mp hy with m | m
          · exact hm y m
          · rw [List.mem_singleton.mp m]; exact hne'
        have inv2 := sort_inner inv1 (by rw [hl1']; simp) hl2
        obtain ⟨s2, m2⟩ := inv2
        refine ⟨?_, m2, by simp only; omega⟩
        simp only
        rw [s2, hl1', sumL_append, hi3v, ← hs, hd]
        simp [sumL, tv, hne']
        abel
      · rename_i hn
        have hn' : i2 = ssa_sym.sym.NONE := UScalar.eq_of_val_eq (by simpa using hn)
        obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
        have hi3v := BeamcProofs.Ssa.add1_ok _ _ hi3
        refine ⟨?_, hm, by simp only; omega⟩
        simp only
        rw [hi3v, ← hs, hd, hn', tv_none]
        abel
    · okc step
  · rintro ⟨lv, ii⟩ r ⟨hs, hm, hle⟩ step
    simp only at hs hm hle
    unfold ssa_sym.sym.Arena.rebuild_loop1.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨i2, b⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      replace step : (if (i2 != ssa_sym.sym.NONE) = true then (do
            let live1 ← alloc.vec.Vec.push lv (i2, b)
            let live2 ← ssa_sym.sym.Arena.rebuild_loop1_loop0 live1 (alloc.vec.Vec.len lv)
            let i3 ← ii + 1#usize
            ok (cont (live2, i3)))
          else (do
            let i3 ← ii + 1#usize
            ok (cont (lv, i3)))) = ok (done r) := step
      split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
    · rename_i hge
      okc step
      have : terms.val.length ≤ ii.val := by simpa using hge
      rw [List.drop_eq_nil_of_le this] at hs
      exact ⟨by simpa [sumL] using hs, hm⟩

/-! ## `rebuild`: the folds build the sum in the arena -/

theorem prefix_getElem? {α} {l1 l2 : List α} (h : l1 <+: l2) {i : Nat} {x : α} (hx : l1[i]? = some x) :
    l2[i]? = some x := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]
  exact hx

theorem SumVal.of_prefix {ar T : Arena} (hv : SumVal ρ T) (h : ar.nodes.val <+: T.nodes.val) :
    SumVal ρ ar :=
  ⟨fun i c hi => hv.imm i c (prefix_getElem? h hi), fun i a b hi => hv.add i a b (prefix_getElem? h hi),
    fun i a b hi => hv.sub i a b (prefix_getElem? h hi), le_trans h.length_le hv.small,
    fun i a b hi => hv.band i a b (prefix_getElem? h hi), fun i a b hi => hv.bor i a b (prefix_getElem? h hi),
    fun i a b hi => hv.bxor i a b (prefix_getElem? h hi), fun i a b hi => hv.mul i a b (prefix_getElem? h hi)⟩

/-- A node `intern` returns, read in any later arena without overflow. -/
theorem intern_node {ar ar' T : Arena} {n : Node} {id : Std.U32}
    (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar')) (hT : ar'.nodes.val <+: T.nodes.val)
    (ho : ar'.overflow = false) :
    T.nodes.val[id.val]? = some n ∧ ar.nodes.val <+: T.nodes.val ∧ ar.overflow = false := by
  obtain ⟨hp, hs, hn⟩ := intern_ok h
  refine ⟨prefix_getElem? hT (hn ho), hp.trans hT, ?_⟩
  cases e : ar.overflow
  · rfl
  · rw [hs e] at ho; cases ho

variable (ρ) in
/-- The word an accumulator stands for (`NONE`: nothing yet, 0). -/
def accVal (acc : Std.U32) : BitVec 64 := if acc = ssa_sym.sym.NONE then 0 else ρ acc.val

variable (ρ) in
def posS (v : List (Std.U32 × Bool)) : BitVec 64 := (v.map fun x => if x.2 then 0 else ρ x.1.val).sum

variable (ρ) in
def negS (v : List (Std.U32 × Bool)) : BitVec 64 := (v.map fun x => if x.2 then ρ x.1.val else 0).sum

theorem sumL_pos_neg (v : List (Std.U32 × Bool)) (hm : ∀ x ∈ v, x.1 ≠ ssa_sym.sym.NONE) :
    sumL ρ v = posS ρ v - negS ρ v := by
  induction v with
  | nil => simp [sumL, posS, negS]
  | cons x xs ih =>
    have hx := hm x (List.mem_cons_self)
    have ih' := ih (fun y hy => hm y (List.mem_cons_of_mem _ hy))
    simp only [sumL, posS, negS, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih']
    obtain ⟨a, s⟩ := x
    simp only at hx
    cases s <;> simp [tv, sgn, hx] <;> abel

theorem take_succ_sum {v : List (Std.U32 × Bool)} {i : Nat} (hi : i < v.length) (f : Std.U32 × Bool → BitVec 64) :
    ((v.take (i + 1)).map f).sum = ((v.take i).map f).sum + f v[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton]

/-- What the positive fold keeps. -/
def Fold2 (ar0 : Arena) (live : List (Std.U32 × Bool)) (x : Arena × Std.U32 × Std.Usize) : Prop :=
  x.2.2.val ≤ live.length ∧ ar0.nodes.val <+: x.1.nodes.val ∧ (ar0.overflow = true → x.1.overflow = true) ∧
    ∀ T, SumVal ρ T → x.1.nodes.val <+: T.nodes.val → x.1.overflow = false →
      accVal ρ x.2.1 = posS ρ (live.take x.2.2.val)

theorem fold2_sound {ar0 out : Arena} {live : alloc.vec.Vec (Std.U32 × Bool)} {accOut : Std.U32}
    (hm : ∀ x ∈ live.val, x.1 ≠ ssa_sym.sym.NONE)
    (h : ssa_sym.sym.Arena.rebuild_loop2 ar0 live ssa_sym.sym.NONE 0#usize = ok (out, accOut)) :
    ar0.nodes.val <+: out.nodes.val ∧ (ar0.overflow = true → out.overflow = true) ∧
      ∀ T, SumVal ρ T → out.nodes.val <+: T.nodes.val → out.overflow = false →
        accVal ρ accOut = posS ρ live.val := by
  unfold ssa_sym.sym.Arena.rebuild_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (Fold2 (ρ := ρ) ar0 live.val)
    (fun (r : Arena × Std.U32) => ar0.nodes.val <+: r.1.nodes.val ∧ (ar0.overflow = true → r.1.overflow = true) ∧
      ∀ T, SumVal ρ T → r.1.nodes.val <+: T.nodes.val → r.1.overflow = false →
        accVal ρ r.2 = posS ρ live.val) ?_ ?_ _ _ ⟨by simp, List.prefix_refl _, id,
          fun _ _ _ _ => by simp [accVal, posS]⟩ h
  · rintro ⟨self, acc, i⟩ x' ⟨hle, hp0, hs0, hacc⟩ step
    simp only at hle hp0 hs0 hacc
    unfold ssa_sym.sym.Arena.rebuild_loop2.body at step
    try dsimp only at step
    split at step
    · rename_i hlt
      have hlt' : i.val < live.val.length := by simpa using hlt
      obtain ⟨⟨i2, b⟩, h2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨h2b, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h2
      have hi2 : i2 ≠ ssa_sym.sym.NONE := by
        have := hm _ (List.getElem_mem h2b); rw [← e2] at this; exact this
      obtain ⟨⟨self1, acc1⟩, hbr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
      have hi3v := BeamcProofs.Ssa.add1_ok _ _ hi3
      okc step
      have ts := take_succ_sum hlt' (fun x => if x.2 then 0 else ρ x.1.val)
      rw [← e2] at ts
      refine ⟨by simp only; omega, ?_⟩
      simp only
      split at hbr
      · rename_i hb
        okc hbr
        refine ⟨hp0, hs0, fun T hv hT ho => ?_⟩
        have h0 := hacc T hv hT ho
        unfold posS at h0 ⊢
        rw [hi3v, ts, h0]
        simp [hb]
      · rename_i hb
        split at hbr
        · rename_i hn
          okc hbr
          refine ⟨hp0, hs0, fun T hv hT ho => ?_⟩
          have h0 := hacc T hv hT ho
          unfold posS at h0 ⊢
          rw [hi3v, ts, ← h0, hn]
          simp [accVal, hi2, hb]
        · rename_i hn
          obtain ⟨⟨acc2, self2⟩, hint, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          okc hbr
          obtain ⟨hp1, hs1, -⟩ := intern_ok hint
          refine ⟨hp0.trans hp1, fun e => hs1 (hs0 e), fun T hv hT ho => ?_⟩
          obtain ⟨hnode, hpT, ho0⟩ := intern_node hint hT ho
          have h0 := hacc T hv hpT ho0
          unfold posS at h0 ⊢
          rw [hi3v, ts, ← h0]
          have hne := id_ne_none hv hnode
          simp only [accVal, hne, hn, if_false]
          rw [hv.add _ _ _ hnode]
          simp [hb]
    · okc step
  · rintro ⟨self, acc, i⟩ r ⟨hle, hp0, hs0, hacc⟩ step
    simp only at hle hp0 hs0 hacc
    unfold ssa_sym.sym.Arena.rebuild_loop2.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · rename_i hge
      okc step
      have : live.val.length ≤ i.val := by simpa using hge
      refine ⟨hp0, hs0, fun T hv hT ho => ?_⟩
      rw [hacc T hv hT ho, List.take_of_length_le this]

theorem imm_node {ar ar' T : Arena} {c : Std.U64} {id : Std.U32}
    (h : ssa_sym.sym.Arena.imm ar c = ok (id, ar')) (hT : ar'.nodes.val <+: T.nodes.val)
    (ho : ar'.overflow = false) (hv : SumVal ρ T) :
    ρ id.val = c.bv ∧ ar.nodes.val <+: T.nodes.val ∧ ar.overflow = false ∧ id ≠ ssa_sym.sym.NONE := by
  unfold ssa_sym.sym.Arena.imm at h
  obtain ⟨hn, hp, ho0⟩ := intern_node h hT ho
  exact ⟨hv.imm _ _ hn, hp, ho0, id_ne_none hv hn⟩

theorem imm_grow {ar ar' : Arena} {c : Std.U64} {id : Std.U32}
    (h : ssa_sym.sym.Arena.imm ar c = ok (id, ar')) :
    ar.nodes.val <+: ar'.nodes.val ∧ (ar.overflow = true → ar'.overflow = true) := by
  unfold ssa_sym.sym.Arena.imm at h
  obtain ⟨hp, hs, -⟩ := intern_ok h
  exact ⟨hp, hs⟩

/-- What the negative fold keeps. -/
def Fold3 (ar0 : Arena) (live : List (Std.U32 × Bool)) (x : Arena × Std.U32 × Std.Usize) : Prop :=
  x.2.2.val ≤ live.length ∧ ar0.nodes.val <+: x.1.nodes.val ∧ (ar0.overflow = true → x.1.overflow = true) ∧
    ∀ T, SumVal ρ T → x.1.nodes.val <+: T.nodes.val → x.1.overflow = false →
      accVal ρ x.2.1 = posS ρ live - negS ρ (live.take x.2.2.val)

theorem fold3_sound {ar0 out : Arena} {live : alloc.vec.Vec (Std.U32 × Bool)} {acc0 accOut : Std.U32}
    (hm : ∀ x ∈ live.val, x.1 ≠ ssa_sym.sym.NONE)
    (h0 : ∀ T, SumVal ρ T → ar0.nodes.val <+: T.nodes.val → ar0.overflow = false →
      accVal ρ acc0 = posS ρ live.val)
    (h : ssa_sym.sym.Arena.rebuild_loop3 ar0 live acc0 0#usize = ok (out, accOut)) :
    ar0.nodes.val <+: out.nodes.val ∧ (ar0.overflow = true → out.overflow = true) ∧
      ∀ T, SumVal ρ T → out.nodes.val <+: T.nodes.val → out.overflow = false →
        accVal ρ accOut = posS ρ live.val - negS ρ live.val := by
  unfold ssa_sym.sym.Arena.rebuild_loop3 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (Fold3 (ρ := ρ) ar0 live.val)
    (fun (r : Arena × Std.U32) => ar0.nodes.val <+: r.1.nodes.val ∧ (ar0.overflow = true → r.1.overflow = true) ∧
      ∀ T, SumVal ρ T → r.1.nodes.val <+: T.nodes.val → r.1.overflow = false →
        accVal ρ r.2 = posS ρ live.val - negS ρ live.val) ?_ ?_ _ _ ⟨by simp, List.prefix_refl _, id,
          fun T hv hT ho => by rw [h0 T hv hT ho]; simp [negS]⟩ h
  · rintro ⟨self, acc, i⟩ x' ⟨hle, hp0, hs0, hacc⟩ step
    simp only at hle hp0 hs0 hacc
    unfold ssa_sym.sym.Arena.rebuild_loop3.body at step
    try dsimp only at step
    split at step
    · rename_i hlt
      have hlt' : i.val < live.val.length := by simpa using hlt
      obtain ⟨⟨i2, b⟩, h2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨h2b, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h2
      obtain ⟨⟨self1, acc1⟩, hbr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
      have hi3v := BeamcProofs.Ssa.add1_ok _ _ hi3
      okc step
      have ts := take_succ_sum hlt' (fun x => if x.2 then ρ x.1.val else 0)
      rw [← e2] at ts
      refine ⟨by simp only; omega, ?_⟩
      simp only
      split at hbr
      · rename_i hb
        obtain ⟨⟨self2, base⟩, hbase, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        obtain ⟨⟨acc2, self3⟩, hint, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        okc hbr
        obtain ⟨hp3, hs3, -⟩ := intern_ok hint
        split at hbase
        · rename_i hn
          obtain ⟨⟨base1, s3⟩, himm, hbase⟩ := (bind_eq_ok _ _ _).mp hbase
          okc hbase
          obtain ⟨hpi, hsi⟩ := imm_grow himm
          refine ⟨(hp0.trans hpi).trans hp3, fun e => hs3 (hsi (hs0 e)), fun T hv hT ho => ?_⟩
          obtain ⟨hnode, hpT, ho2⟩ := intern_node hint hT ho
          obtain ⟨hb0, hpT0, ho0, -⟩ := imm_node himm hpT ho2 hv
          have h1 := hacc T hv hpT0 ho0
          unfold negS at h1 ⊢
          rw [hi3v, ts]
          have hne := id_ne_none hv hnode
          simp only [accVal, hne, if_false]
          rw [hv.sub _ _ _ hnode, hb0]
          simp only [accVal, hn, if_true] at h1
          rw [show posS ρ live.val - ((List.map (fun x => if x.2 = true then ρ ↑x.1 else 0)
              (List.take (↑i) live.val)).sum + (if (i2, b).2 = true then ρ ↑(i2, b).1 else 0)) =
            (posS ρ live.val - (List.map (fun x => if x.2 = true then ρ ↑x.1 else 0)
              (List.take (↑i) live.val)).sum) - (if (i2, b).2 = true then ρ ↑(i2, b).1 else 0) by abel,
            ← h1]
          simp [hb]
        · rename_i hn
          okc hbase
          refine ⟨hp0.trans hp3, fun e => hs3 (hs0 e), fun T hv hT ho => ?_⟩
          obtain ⟨hnode, hpT, ho2⟩ := intern_node hint hT ho
          have h1 := hacc T hv hpT ho2
          unfold negS at h1 ⊢
          rw [hi3v, ts]
          have hne := id_ne_none hv hnode
          simp only [accVal, hne, if_false]
          rw [hv.sub _ _ _ hnode]
          simp only [accVal, hn, if_false] at h1
          rw [show posS ρ live.val - ((List.map (fun x => if x.2 = true then ρ ↑x.1 else 0)
              (List.take (↑i) live.val)).sum + (if (i2, b).2 = true then ρ ↑(i2, b).1 else 0)) =
            (posS ρ live.val - (List.map (fun x => if x.2 = true then ρ ↑x.1 else 0)
              (List.take (↑i) live.val)).sum) - (if (i2, b).2 = true then ρ ↑(i2, b).1 else 0) by abel,
            ← h1]
          simp [hb]
      · rename_i hb
        okc hbr
        refine ⟨hp0, hs0, fun T hv hT ho => ?_⟩
        have h1 := hacc T hv hT ho
        unfold negS at h1 ⊢
        rw [hi3v, ts, h1]
        simp [hb]
    · okc step
  · rintro ⟨self, acc, i⟩ r ⟨hle, hp0, hs0, hacc⟩ step
    simp only at hle hp0 hs0 hacc
    unfold ssa_sym.sym.Arena.rebuild_loop3.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · rename_i hge
      okc step
      have : live.val.length ≤ i.val := by simpa using hge
      refine ⟨hp0, hs0, fun T hv hT ho => ?_⟩
      rw [hacc T hv hT ho, List.take_of_length_le this]

/-- **`rebuild` is sound**: its node is the live sum plus the constant, in any later arena without
overflow; the arena only grows. -/
theorem rebuild_sound {ar ar' : Arena} {terms terms1 : alloc.vec.Vec (Std.U32 × Bool)} {k : Std.U64}
    {r : Std.U32} (h : ssa_sym.sym.Arena.rebuild ar terms k = ok (r, ar', terms1)) :
    ar.nodes.val <+: ar'.nodes.val ∧ (ar.overflow = true → ar'.overflow = true) ∧
      ∀ T, SumVal ρ T → ar'.nodes.val <+: T.nodes.val → ar'.overflow = false →
        ρ r.val = sumL ρ terms.val + k.bv := by
  unfold ssa_sym.sym.Arena.rebuild at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨live, hlive, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨self1, acc⟩, hf2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨self2, acc1⟩, hf3, h⟩ := (bind_eq_ok _ _ _).mp h
  have hc := cancel_sound (ρ := ρ) ht1
  obtain ⟨hsum, hm⟩ := sort_sound (ρ := ρ) (live := live) hlive
  obtain ⟨p2, s2, a2⟩ := fold2_sound (ρ := ρ) hm hf2
  obtain ⟨p3, s3, a3⟩ := fold3_sound (ρ := ρ) hm a2 hf3
  have total : ∀ T, SumVal ρ T → self2.nodes.val <+: T.nodes.val → self2.overflow = false →
      accVal ρ acc1 = sumL ρ terms.val := by
    intro T hv hT ho
    rw [a3 T hv hT ho, ← sumL_pos_neg _ hm, hsum, hc]
  replace h : (if acc1 = ssa_sym.sym.NONE then (do
        let (acc2, self3) ← ssa_sym.sym.Arena.imm self2 k
        ok (acc2, self3, t1))
      else if k = 0#u64 then ok (acc1, self2, t1)
      else (do
        let (c, self3) ← ssa_sym.sym.Arena.imm self2 k
        let (acc2, self4) ← ssa_sym.sym.Arena.intern self3 (BeamcCore.Opt.ssa_sym.sym.Node.Add acc1 c)
        ok (acc2, self4, t1))) = ok (r, ar', terms1) := h
  split at h
  · rename_i hn
    obtain ⟨⟨acc2, self3⟩, himm, h⟩ := (bind_eq_ok _ _ _).mp h
    okc h
    obtain ⟨pi, si⟩ := imm_grow himm
    refine ⟨(p2.trans p3).trans pi, fun e => si (s3 (s2 e)), fun T hv hT ho => ?_⟩
    obtain ⟨hk, hpT, ho0, -⟩ := imm_node himm hT ho hv
    have tt := total T hv hpT ho0
    simp only [accVal, hn, if_true] at tt
    rw [hk, ← tt]
    simp
  · rename_i hn
    split at h
    · rename_i hk0
      okc h
      refine ⟨p2.trans p3, fun e => s3 (s2 e), fun T hv hT ho => ?_⟩
      have tt := total T hv hT ho
      simp only [accVal, hn, if_false] at tt
      rw [tt, hk0]
      simp
    · obtain ⟨⟨c, self3⟩, himm, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨acc2, self4⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
      okc h
      obtain ⟨pi, si⟩ := imm_grow himm
      obtain ⟨p4, s4, -⟩ := intern_ok hint
      refine ⟨((p2.trans p3).trans pi).trans p4, fun e => s4 (si (s3 (s2 e))), fun T hv hT ho => ?_⟩
      obtain ⟨hnode, hpT, ho3⟩ := intern_node hint hT ho
      obtain ⟨hk, hpT2, ho2, -⟩ := imm_node himm hpT ho3 hv
      have tt := total T hv hpT2 ho2
      simp only [accVal, hn, if_false] at tt
      rw [hv.add _ _ _ hnode, tt, hk]

/-- **`Arena::add` is sound**: its node is `a ± b` in any later arena without overflow. -/
theorem add_sound {ar ar' : Arena} {a b r : Std.U32} {neg : Bool}
    (h : ssa_sym.sym.Arena.add ar a b neg = ok (r, ar')) :
    ar.nodes.val <+: ar'.nodes.val ∧ (ar.overflow = true → ar'.overflow = true) ∧
      ∀ T, SumVal ρ T → ar'.nodes.val <+: T.nodes.val → ar'.overflow = false →
        ρ r.val = ρ a.val + sgn neg (ρ b.val) := by
  unfold ssa_sym.sym.Arena.add at h
  obtain ⟨⟨b1, terms, k⟩, hfa, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨terms1, k1, ok1⟩, hfb, h⟩ := (bind_eq_ok _ _ _).mp h
  have fa := flatten_sound (ρ := ρ) ar a false _ _ _ hfa
  replace h : (if ok1 then (do
        let (i, self1, _) ← ssa_sym.sym.Arena.rebuild ar terms1 k1
        ok (i, self1))
      else (do
        let n ← if neg then ok (BeamcCore.Opt.ssa_sym.sym.Node.Sub a b)
          else ok (BeamcCore.Opt.ssa_sym.sym.Node.Add a b)
        ssa_sym.sym.Arena.intern ar n)) = ok (r, ar') := h
  split at h
  · rename_i hok
    obtain ⟨⟨i, self1, t'⟩, hreb, h⟩ := (bind_eq_ok _ _ _).mp h
    okc h
    obtain ⟨pr, sr, vr⟩ := rebuild_sound (ρ := ρ) hreb
    refine ⟨pr, sr, fun T hv hT ho => ?_⟩
    have hva := SumVal.of_prefix hv (pr.trans hT)
    rw [vr T hv hT ho]
    -- the two flattens
    split at hfb
    · rename_i hb1
      obtain ⟨⟨ok2, terms2, k2⟩, hf2, hfb⟩ := (bind_eq_ok _ _ _).mp hfb
      okc hfb
      have f1 := fa hva hb1
      have f2 := flatten_sound (ρ := ρ) ar b neg _ _ _ hf2 hva hok
      simp only at f1 f2
      rw [f2, f1]
      simp [sumL, sgn]
    · okc hfb
      simp at hok
  · rename_i hok
    obtain ⟨n, hn', h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hp, hs, hn⟩ := intern_ok h
    refine ⟨hp, hs, fun T hv hT ho => ?_⟩
    have hnode := prefix_getElem? hT (hn ho)
    split at hn'
    · rename_i hneg
      okc hn'
      rw [hv.sub _ _ _ hnode, hneg]
      simp [sgn, BitVec.sub_eq_add_neg]
    · rename_i hneg
      okc hn'
      rw [hv.add _ _ _ hnode]
      simp [sgn, hneg]

/-! ## `Arena::alu` -/

/-- The word operation an `AluOp` stands for. -/
def aluW : beamc_core.mach.AluOp → BitVec 64 → BitVec 64 → BitVec 64
  | .Add, x, y => x + y
  | .Sub, x, y => x - y
  | .And, x, y => x &&& y
  | .Or, x, y => x ||| y
  | .Xor, x, y => x ^^^ y
  | .Mul, x, y => x * y

theorem imm_of_some {ar : Arena} {a : Std.U32} {c : Std.U64}
    (h : ssa_sym.sym.Arena.imm_of ar a = ok (some c)) : ar.nodes.val[a.val]? = some (.Imm c) := by
  unfold ssa_sym.sym.Arena.imm_of at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn' := get_ok hn
  cases n <;> okc h
  exact hn'

theorem order_pair {a b x y : Std.U32}
    (h : (if a <= b then ok (a, b) else ok (b, a) : Result (Std.U32 × Std.U32)) = ok (x, y)) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  split at h
  · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact Or.inl ⟨e.1.symm, e.2.symm⟩
  · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact Or.inr ⟨e.1.symm, e.2.symm⟩

/-- Facts every `alu` result needs: the arena grows, `overflow` stays. -/
def Grows (ar ar' : Arena) : Prop := ar.nodes.val <+: ar'.nodes.val ∧ (ar.overflow = true → ar'.overflow = true)

theorem grows_refl (ar : Arena) : Grows ar ar := ⟨List.prefix_refl _, id⟩

theorem intern_grows {ar ar' : Arena} {n : Node} {id : Std.U32}
    (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar')) : Grows ar ar' := by
  obtain ⟨hp, hs, -⟩ := intern_ok h; exact ⟨hp, hs⟩

theorem imm_grows {ar ar' : Arena} {c : Std.U64} {id : Std.U32}
    (h : ssa_sym.sym.Arena.imm ar c = ok (id, ar')) : Grows ar ar' := imm_grow h

/-- A commutative, idempotent-on-equal node build (`and` / `or`): `x = y` returns `x`, otherwise
interns the ordered node. -/
theorem comm_idem {ar ar' T : Arena} {a b x y r : Std.U32} {f : BitVec 64 → BitVec 64 → BitVec 64}
    {mk : Std.U32 → Std.U32 → Node}
    (fcomm : ∀ u v, f u v = f v u) (fidem : ∀ u, f u u = u)
    (fnode : ∀ i x y, T.nodes.val[i]? = some (mk x y) → ρ i = f (ρ x.val) (ρ y.val))
    (hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (h : (if x = y then ok (x, ar) else ssa_sym.sym.Arena.intern ar (mk x y)) = ok (r, ar'))
    (hT : ar'.nodes.val <+: T.nodes.val) (ho : ar'.overflow = false) :
    ρ r.val = f (ρ a.val) (ρ b.val) := by
  split at h
  · rename_i he
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [he, fidem]
  · obtain ⟨hn, -, -⟩ := intern_node h hT ho
    rw [fnode _ _ _ hn]
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact fcomm _ _

theorem comm_idem_grows {ar ar' : Arena} {x y r : Std.U32} {mk : Std.U32 → Std.U32 → Node}
    (h : (if x = y then ok (x, ar) else ssa_sym.sym.Arena.intern ar (mk x y)) = ok (r, ar')) :
    Grows ar ar' := by
  split at h
  · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    exact grows_refl _
  · exact intern_grows h

/-- A constant fold: `imm (f x y)` for the constants of `a` and `b`. -/
theorem const_fold {ar ar' T : Arena} {a b r : Std.U32} {x y c : Std.U64}
    (hca : ssa_sym.sym.Arena.imm_of ar a = ok (some x)) (hcb : ssa_sym.sym.Arena.imm_of ar b = ok (some y))
    (h : ssa_sym.sym.Arena.imm ar c = ok (r, ar')) (hv : SumVal ρ T)
    (hT : ar'.nodes.val <+: T.nodes.val) (ho : ar'.overflow = false) :
    ρ r.val = c.bv ∧ ρ a.val = x.bv ∧ ρ b.val = y.bv := by
  obtain ⟨hc, hpT, -, -⟩ := imm_node h hT ho hv
  exact ⟨hc, hv.imm _ _ (prefix_getElem? hpT (imm_of_some hca)),
    hv.imm _ _ (prefix_getElem? hpT (imm_of_some hcb))⟩

/-- **`Arena::alu` is sound**: its node is `op a b` in any later arena without overflow. -/
theorem alu_sound {ar ar' : Arena} {op : beamc_core.mach.AluOp} {a b r : Std.U32}
    (h : ssa_sym.sym.Arena.alu ar op a b = ok (r, ar')) :
    Grows ar ar' ∧ ∀ T, SumVal ρ T → ar'.nodes.val <+: T.nodes.val → ar'.overflow = false →
      ρ r.val = aluW op (ρ a.val) (ρ b.val) := by
  unfold ssa_sym.sym.Arena.alu at h
  obtain ⟨ca, hca, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cb, hcb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases op
  case Add =>
    obtain ⟨hp, hs, hv⟩ := add_sound (ρ := ρ) h
    exact ⟨⟨hp, hs⟩, fun T v hT ho => by rw [hv T v hT ho]; simp [aluW, sgn]⟩
  case Sub =>
    obtain ⟨hp, hs, hv⟩ := add_sound (ρ := ρ) h
    exact ⟨⟨hp, hs⟩, fun T v hT ho => by rw [hv T v hT ho]; simp [aluW, sgn, BitVec.sub_eq_add_neg]⟩
  -- the ordered, commutative builds
  case And =>
    have build : ∀ (x y : Std.U32), (if a <= b then ok (a, b) else ok (b, a) : Result _) = ok (x, y) →
        (if x = y then ok (x, ar) else ssa_sym.sym.Arena.intern ar (.And x y)) = ok (r, ar') →
        Grows ar ar' ∧ ∀ T, SumVal ρ T → ar'.nodes.val <+: T.nodes.val → ar'.overflow = false →
          ρ r.val = aluW .And (ρ a.val) (ρ b.val) := fun x y hxy hb =>
      ⟨comm_idem_grows hb, fun T hv hT ho =>
        comm_idem (fun u v => BitVec.and_comm u v) (fun u => BitVec.and_self (x := u))
          (fun i x y hi => hv.band i x y hi) (order_pair hxy) hb hT ho⟩
    cases ca
    · obtain ⟨⟨x, y⟩, hxy, h⟩ := (bind_eq_ok _ _ _).mp h
      exact build x y hxy h
    · rename_i cx
      cases cb
      · obtain ⟨⟨x, y⟩, hxy, h⟩ := (bind_eq_ok _ _ _).mp h
        exact build x y hxy h
      · rename_i cy
        obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective hi; subst e
        refine ⟨imm_grows h, fun T hv hT ho => ?_⟩
        obtain ⟨h1, h2, h3⟩ := const_fold hca hcb h hv hT ho
        rw [h1, h2, h3]; simp [aluW]
  case Or =>
    have build : ∀ (x y : Std.U32), (if a <= b then ok (a, b) else ok (b, a) : Result _) = ok (x, y) →
        (if x = y then ok (x, ar) else ssa_sym.sym.Arena.intern ar (.Or x y)) = ok (r, ar') →
        Grows ar ar' ∧ ∀ T, SumVal ρ T → ar'.nodes.val <+: T.nodes.val → ar'.overflow = false →
          ρ r.val = aluW .Or (ρ a.val) (ρ b.val) := fun x y hxy hb =>
      ⟨comm_idem_grows hb, fun T hv hT ho =>
        comm_idem (fun u v => BitVec.or_comm u v) (fun u => BitVec.or_self (x := u))
          (fun i x y hi => hv.bor i x y hi) (order_pair hxy) hb hT ho⟩
    cases ca
    · obtain ⟨⟨x, y⟩, hxy, h⟩ := (bind_eq_ok _ _ _).mp h
      exact build x y hxy h
    · rename_i cx
      cases cb
      · obtain ⟨⟨x, y⟩, hxy, h⟩ := (bind_eq_ok _ _ _).mp h
        exact build x y hxy h
      · rename_i cy
        obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective hi; subst e
        refine ⟨imm_grows h, fun T hv hT ho => ?_⟩
        obtain ⟨h1, h2, h3⟩ := const_fold hca hcb h hv hT ho
        rw [h1, h2, h3]; simp [aluW]
  case Xor =>
    have build : (if a = b then ssa_sym.sym.Arena.imm ar 0#u64 else (do
          let (x, y) ← (if a <= b then ok (a, b) else ok (b, a) : Result _)
          ssa_sym.sym.Arena.intern ar (.Xor x y))) = ok (r, ar') →
        Grows ar ar' ∧ ∀ T, SumVal ρ T → ar'.nodes.val <+: T.nodes.val → ar'.overflow = false →
          ρ r.val = aluW .Xor (ρ a.val) (ρ b.val) := by
      intro hb
      split at hb
      · rename_i he
        refine ⟨imm_grows hb, fun T hv hT ho => ?_⟩
        obtain ⟨hc, -, -, -⟩ := imm_node hb hT ho hv
        rw [hc, he]; simp [aluW]
      · obtain ⟨⟨x, y⟩, hxy, hb⟩ := (bind_eq_ok _ _ _).mp hb
        refine ⟨intern_grows hb, fun T hv hT ho => ?_⟩
        obtain ⟨hn, -, -⟩ := intern_node hb hT ho
        rw [hv.bxor _ _ _ hn]
        rcases order_pair hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact BitVec.xor_comm _ _
    cases ca
    · exact build h
    · rename_i cx
      cases cb
      · exact build h
      · rename_i cy
        obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective hi; subst e
        refine ⟨imm_grows h, fun T hv hT ho => ?_⟩
        obtain ⟨h1, h2, h3⟩ := const_fold hca hcb h hv hT ho
        rw [h1, h2, h3]; simp [aluW]
  case Mul =>
    have build : ∀ (x y : Std.U32), (if a <= b then ok (a, b) else ok (b, a) : Result _) = ok (x, y) →
        ssa_sym.sym.Arena.intern ar (.Mul x y) = ok (r, ar') →
        Grows ar ar' ∧ ∀ T, SumVal ρ T → ar'.nodes.val <+: T.nodes.val → ar'.overflow = false →
          ρ r.val = aluW .Mul (ρ a.val) (ρ b.val) := fun x y hxy hb => by
      refine ⟨intern_grows hb, fun T hv hT ho => ?_⟩
      obtain ⟨hn, -, -⟩ := intern_node hb hT ho
      rw [hv.mul _ _ _ hn]
      rcases order_pair hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact BitVec.mul_comm _ _
    cases ca
    · obtain ⟨⟨x, y⟩, hxy, h⟩ := (bind_eq_ok _ _ _).mp h
      exact build x y hxy h
    · rename_i cx
      cases cb
      · obtain ⟨⟨x, y⟩, hxy, h⟩ := (bind_eq_ok _ _ _).mp h
        exact build x y hxy h
      · rename_i cy
        obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective hi; subst e
        refine ⟨imm_grows h, fun T hv hT ho => ?_⟩
        obtain ⟨h1, h2, h3⟩ := const_fold hca hcb h hv hT ho
        rw [h1, h2, h3]; simp [aluW]

end BeamcProofs.CertCheck.AddSound
