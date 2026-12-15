import BeamcProofs.CertCheck.AddSound
import BeamcProofs.CertCheck.Live
import BeamcProofs.CertCheck.Rebuild
import BeamcProofs.CertCheck.LiveStep

/-!
# What `Arena.add` reaches (for `LiveCover`, WIP)

`flatten` collects terms the node reaches through `Add` / `Sub` (`Kid`).
-/

namespace BeamcProofs.CertCheck.AddReach

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open BeamcProofs.CertCheck.ArenaFacts
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.LiveStep
open BeamcProofs.CertCheck.Coh (wArena_prefix)
open BeamcProofs.CertCheck.SubstMemo (vec_index_mut_ok mem_set_or)
open BeamcProofs.CertCheck.AddSound (Grows grows_refl intern_grows imm_grows intern_node)

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-- The flatten postcondition: every term is an input term or reached from the node. -/
def FlatReach (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (id : Std.U32)
    (terms : alloc.vec.Vec (Std.U32 × Bool))
    (out : Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.U64) : Prop :=
  ∀ t ∈ out.2.1.val, t ∈ terms.val ∨ Reaches (wArena ar) id.val t.1.val

theorem kid_add {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {i : Nat} {a b : Std.U32}
    (hn : ar.nodes.val[i]? = some (.Add a b)) :
    Kid (wArena ar) i a.val ∧ Kid (wArena ar) i b.val := by
  have hw := BeamcProofs.CertCheck.Rebuild.w_plain hn (by simp [decodeLeaf])
  exact ⟨⟨_, hw, rfl, a, by simp [ofExtracted, kidsW], rfl⟩,
    ⟨_, hw, rfl, b, by simp [ofExtracted, kidsW], rfl⟩⟩

theorem kid_sub {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {i : Nat} {a b : Std.U32}
    (hn : ar.nodes.val[i]? = some (.Sub a b)) :
    Kid (wArena ar) i a.val ∧ Kid (wArena ar) i b.val := by
  have hw := BeamcProofs.CertCheck.Rebuild.w_plain hn (by simp [decodeLeaf])
  exact ⟨⟨_, hw, rfl, a, by simp [ofExtracted, kidsW], rfl⟩,
    ⟨_, hw, rfl, b, by simp [ofExtracted, kidsW], rfl⟩⟩

unseal Result in
/-- **`flatten` only collects what the node reaches.** -/
theorem flatten_reach (ar : BeamcCore.Opt.ssa_sym.sym.Arena) : ∀ (id : Std.U32) (sign : Bool)
    (terms : alloc.vec.Vec (Std.U32 × Bool)) (k : Std.U64) out,
    ssa_sym.sym.Arena.flatten ar id sign terms k = ok out → FlatReach ar id terms out := by
  refine ssa_sym.sym.Arena.flatten.fixpoint_induct ar
    (fun f => ∀ id sign terms k out, f id sign terms k = ok out → FlatReach ar id terms out) ?_ ?_
  · apply Lean.Order.admissible_pi; intro id
    apply Lean.Order.admissible_pi; intro sign
    apply Lean.Order.admissible_pi; intro terms
    apply Lean.Order.admissible_pi; intro k
    apply Lean.Order.admissible_pi; intro out
    apply Lean.Order.admissible_apply (fun _ (g : Bool → alloc.vec.Vec (Std.U32 × Bool) →
      Std.U64 → Result (Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.U64)) =>
      g sign terms k = ok out → FlatReach ar id terms out) id
    apply Lean.Order.admissible_apply (fun _ (g : alloc.vec.Vec (Std.U32 × Bool) →
      Std.U64 → Result (Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.U64)) =>
      g terms k = ok out → FlatReach ar id terms out) sign
    apply Lean.Order.admissible_apply (fun _ (g : Std.U64 →
      Result (Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.U64)) =>
      g k = ok out → FlatReach ar id terms out) terms
    apply Lean.Order.admissible_apply
      (fun _ (r : Result (Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.U64)) =>
        r = ok out → FlatReach ar id terms out) k
    intro chain hchain hyp run
    exact hyp _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hchain run) rfl
  · intro f fHeld id sign terms k out run
    dsimp only at run
    split at run
    · have e := (Result.ok_injective run).symm
      intro t ht; rw [e] at ht; exact .inl ht
    · obtain ⟨n, hn, run⟩ := (bind_eq_ok _ _ _).mp run
      have hn' := get_ok hn
      cases n
      case Imm c =>
        replace run : (if sign then (do
            let k1 ← lift (core.num.U64.wrapping_sub k c)
            ok (true, terms, k1)) else (do
            let k1 ← lift (core.num.U64.wrapping_add k c)
            ok (true, terms, k1))) = ok out := run
        split at run
        · obtain ⟨k1, -, run⟩ := (bind_eq_ok _ _ _).mp run
          have e := (Result.ok_injective run).symm
          intro t ht; rw [e] at ht; exact .inl ht
        · obtain ⟨k1, -, run⟩ := (bind_eq_ok _ _ _).mp run
          have e := (Result.ok_injective run).symm
          intro t ht; rw [e] at ht; exact .inl ht
      case Add a b =>
        obtain ⟨⟨b1, t1, k1⟩, h1, run⟩ := (bind_eq_ok _ _ _).mp run
        have ka := kid_add hn'
        have i1 := fHeld _ _ _ _ _ h1
        cases b1
        · have e := (Result.ok_injective run).symm
          intro t ht
          rw [e] at ht
          rcases i1 t ht with h | h
          · exact .inl h
          · exact .inr (Relation.ReflTransGen.head ka.1 h)
        · have i2 := fHeld _ _ _ _ _ run
          intro t ht
          rcases i2 t ht with h | h
          · rcases i1 t h with h' | h'
            · exact .inl h'
            · exact .inr (Relation.ReflTransGen.head ka.1 h')
          · exact .inr (Relation.ReflTransGen.head ka.2 h)
      case Sub a b =>
        obtain ⟨⟨b1, t1, k1⟩, h1, run⟩ := (bind_eq_ok _ _ _).mp run
        have ka := kid_sub hn'
        have i1 := fHeld _ _ _ _ _ h1
        cases b1
        · have e := (Result.ok_injective run).symm
          intro t ht
          rw [e] at ht
          rcases i1 t ht with h | h
          · exact .inl h
          · exact .inr (Relation.ReflTransGen.head ka.1 h)
        · have i2 := fHeld _ _ _ _ _ run
          intro t ht
          rcases i2 t ht with h | h
          · rcases i1 t h with h' | h'
            · exact .inl h'
            · exact .inr (Relation.ReflTransGen.head ka.1 h')
          · exact .inr (Relation.ReflTransGen.head ka.2 h)
      all_goals
        obtain ⟨t1, ht1, run⟩ := (bind_eq_ok _ _ _).mp run
        have e := (Result.ok_injective run).symm
        intro t ht
        rw [e] at ht
        simp only at ht
        rw [push_ok _ _ _ ht1] at ht
        rcases List.mem_append.mp ht with h | h
        · exact .inl h
        · simp at h; subst h; exact .inr .refl

/-! ### The term lists of `Arena.rebuild` keep their elements (or `NONE`) -/

/-- Every term is `NONE` or satisfies `P`. -/
def AllP (P : Std.U32 → Prop) (l : List (Std.U32 × Bool)) : Prop :=
  ∀ t ∈ l, t.1 = ssa_sym.sym.NONE ∨ P t.1

theorem AllP.set {P : Std.U32 → Prop} {l : List (Std.U32 × Bool)} (h : AllP P l) (k : Nat)
    {y : Std.U32 × Bool} (hy : y.1 = ssa_sym.sym.NONE ∨ P y.1) : AllP P (l.set k y) := by
  intro t ht
  rcases BeamcProofs.CertCheck.SubstMemo.mem_set_or ht with m | e
  · exact h t m
  · rw [e]; exact hy

theorem AllP.idx {P : Std.U32 → Prop} {v : alloc.vec.Vec (Std.U32 × Bool)} (h : AllP P v.val)
    {i : Std.Usize} {x : Std.U32 × Bool}
    (hx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i = ok x) :
    x.1 = ssa_sym.sym.NONE ∨ P x.1 := by
  obtain ⟨hi, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
  exact h _ (List.getElem_mem hi)

/-- Writing back through `index_mut`. -/
theorem AllP.mut {P : Std.U32 → Prop} {v : alloc.vec.Vec (Std.U32 × Bool)} (h : AllP P v.val)
    {i : Std.Usize} {p : (Std.U32 × Bool) × ((Std.U32 × Bool) → alloc.vec.Vec (Std.U32 × Bool))}
    (hp : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i = ok p)
    {y : Std.U32 × Bool} (hy : y.1 = ssa_sym.sym.NONE ∨ P y.1) : AllP P (p.2 y).val := by
  rw [(BeamcProofs.CertCheck.SubstMemo.vec_index_mut_ok hp).2 y]
  exact h.set _ hy

theorem cancel_inner_allP {P : Std.U32 → Prop} {i : Std.Usize}
    {terms out : alloc.vec.Vec (Std.U32 × Bool)} {j : Std.Usize} {c : Bool}
    (h : ssa_sym.sym.Arena.rebuild_loop0_loop0 terms i j c = ok out) (hp : AllP P terms.val) :
    AllP P out.val := by
  unfold ssa_sym.sym.Arena.rebuild_loop0_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : alloc.vec.Vec (Std.U32 × Bool) × Std.Usize × Bool) => AllP P x.1.val)
    (fun r => AllP P r.val) ?_ ?_ _ _ hp h
  · rintro ⟨t, jj, cc⟩ x' hs step
    unfold ssa_sym.sym.Arena.rebuild_loop0_loop0.body at step
    try dsimp only at step
    split at step
    · split at step
      · exact absurd (Result.ok_injective step) (by simp)
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨t1, c1⟩, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at e
        subst e
        show AllP P t1.val
        split at ht1
        · split at ht1
          · obtain ⟨p1, hp1, ht1⟩ := (bind_eq_ok _ _ _).mp ht1
            obtain ⟨p2, hp2, ht1⟩ := (bind_eq_ok _ _ _).mp ht1
            have e := Result.ok_injective ht1
            simp only [Prod.mk.injEq] at e
            rw [← e.1]
            exact (hs.mut hp1 (.inl rfl)).mut hp2 (.inl rfl)
          · have e := Result.ok_injective ht1
            simp only [Prod.mk.injEq] at e
            rw [← e.1]; exact hs
        · have e := Result.ok_injective ht1
          simp only [Prod.mk.injEq] at e
          rw [← e.1]; exact hs
    · exact absurd (Result.ok_injective step) (by simp)
  · rintro ⟨t, jj, cc⟩ r hs step
    unfold ssa_sym.sym.Arena.rebuild_loop0_loop0.body at step
    try dsimp only at step
    split at step
    · split at step
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e; exact hs
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨t1, c1⟩, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        exact absurd (Result.ok_injective step) (by simp)
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e; exact hs

theorem cancel_allP {P : Std.U32 → Prop} {terms out : alloc.vec.Vec (Std.U32 × Bool)} {i : Std.Usize}
    (h : ssa_sym.sym.Arena.rebuild_loop0 terms i = ok out) (hp : AllP P terms.val) : AllP P out.val := by
  unfold ssa_sym.sym.Arena.rebuild_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : alloc.vec.Vec (Std.U32 × Bool) × Std.Usize) => AllP P x.1.val)
    (fun r => AllP P r.val) ?_ ?_ _ _ hp h
  · rintro ⟨t, ii⟩ x' hs step
    unfold ssa_sym.sym.Arena.rebuild_loop0.body at step
    try dsimp only at step
    split at step
    · obtain ⟨j, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      exact cancel_inner_allP ht1 hs
    · okc step
  · rintro ⟨t, ii⟩ r hs step
    unfold ssa_sym.sym.Arena.rebuild_loop0.body at step
    try dsimp only at step
    split at step
    · obtain ⟨j, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact hs

/-! ### The insertion sort keeps its elements -/

/-- Every term satisfies `P` (no `NONE` left after the sort's filter). -/
def AllS (P : Std.U32 → Prop) (l : List (Std.U32 × Bool)) : Prop := ∀ t ∈ l, P t.1

theorem allS_swap {P : Std.U32 → Prop} {v : List (Std.U32 × Bool)} {i a : Nat} (hi : i < v.length)
    (ha : a < v.length) (inv : AllS P v) : AllS P ((v.set i v[a]).set a v[i]) := by
  intro x hx
  rcases mem_set_or hx with h1 | h1
  · rcases mem_set_or h1 with h2 | h2
    · exact inv x h2
    · subst h2; exact inv _ (List.getElem_mem ha)
  · subst h1; exact inv _ (List.getElem_mem hi)

theorem allS_swap_ok {P : Std.U32 → Prop} {v : alloc.vec.Vec (Std.U32 × Bool)} {i a0 : Std.Usize}
    {t p x1 x2 : Std.U32 × Bool} {bk bk1 : (Std.U32 × Bool) → alloc.vec.Vec (Std.U32 × Bool)}
    (hia : i.val + 1 = a0.val) (hal : a0.val < v.val.length)
    (ht : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i = ok t)
    (hp : p = v.val[a0.val])
    (hb : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) v i =
      ok (x1, bk))
    (hb1 : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Bool)) (bk p) a0 =
      ok (x2, bk1))
    (iv : AllS P v.val) :
    AllS P (bk1 t).val ∧ (bk1 t).val.length = v.val.length := by
  obtain ⟨hil, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ht
  obtain ⟨-, hs⟩ := vec_index_mut_ok hb
  obtain ⟨-, hs1⟩ := vec_index_mut_ok hb1
  rw [hs1, hs, hp]
  exact ⟨allS_swap hil hal iv, by simp⟩

/-- The insertion inner loop keeps `AllS`. -/

theorem sort_inner_allS {P : Std.U32 → Prop} {live out : alloc.vec.Vec (Std.U32 × Bool)} {a : Std.Usize}
    (inv : AllS P live.val) (hal : a.val < live.val.length)
    (h : ssa_sym.sym.Arena.rebuild_loop1_loop0 live a = ok out) : AllS P out.val := by
  unfold ssa_sym.sym.Arena.rebuild_loop1_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : alloc.vec.Vec (Std.U32 × Bool) × Std.Usize) =>
      AllS P x.1.val ∧ x.2.val < x.1.val.length)
    (fun r => AllS P r.val) ?_ ?_ _ _ ⟨inv, hal⟩ h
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
          AllS P (bk1 t).val ∧ i.val < (bk1 t).val.length := by
        intro t x1 x2 bk bk1 ht hb hb1
        obtain ⟨r1, r2⟩ := allS_swap_ok hia hl ht hp hb hb1 iv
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

theorem sort_allS {P : Std.U32 → Prop} {terms out : alloc.vec.Vec (Std.U32 × Bool)}
    (hp : AllP P terms.val)
    (h : ssa_sym.sym.Arena.rebuild_loop1 terms (alloc.vec.Vec.new (Std.U32 × Bool)) 0#usize = ok out) :
    AllS P out.val := by
  unfold ssa_sym.sym.Arena.rebuild_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : alloc.vec.Vec (Std.U32 × Bool) × Std.Usize) => AllS P x.1.val)
    (fun r => AllS P r.val) ?_ ?_ _ _ (by simp [AllS, alloc.vec.Vec.new]) h
  · rintro ⟨lv, ii⟩ x' hm step
    simp only at hm
    unfold ssa_sym.sym.Arena.rebuild_loop1.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨i2, b⟩, h2, step⟩ := (bind_eq_ok _ _ _).mp step
      have hi2 := hp.idx h2
      replace step : (if (i2 != ssa_sym.sym.NONE) = true then (do
            let live1 ← alloc.vec.Vec.push lv (i2, b)
            let live2 ← ssa_sym.sym.Arena.rebuild_loop1_loop0 live1 (alloc.vec.Vec.len lv)
            let i3 ← ii + 1#usize
            ok (cont (live2, i3)))
          else (do
            let i3 ← ii + 1#usize
            ok (cont (lv, i3)))) = ok (cont x') := step
      split at step
      · rename_i hne
        have hne' : i2 ≠ ssa_sym.sym.NONE := by simpa using hne
        obtain ⟨live1, hl1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨live2, hl2, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
        have hl1' := push_ok _ _ _ hl1
        have inv1 : AllS P live1.val := by
          intro y hy
          rw [hl1'] at hy
          rcases List.mem_append.mp hy with m | m
          · exact hm y m
          · rw [List.mem_singleton.mp m]; exact hi2.resolve_left hne'
        exact sort_inner_allS inv1 (by rw [hl1']; simp) hl2
      · obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
        exact hm
    · okc step
  · rintro ⟨lv, ii⟩ r hm step
    simp only at hm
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
    · okc step; exact hm

/-! ### The folds build only from good terms (generic in the goodness predicate) -/

section Gen

variable (C : Arena → Prop) (G : Arena → Std.U32 → Prop)

/-- `G` is closed under the nodes `rebuild` interns, in every admissible arena `C`. -/
structure Closed : Prop where
  add : ∀ T, C T → ∀ (id a b : Std.U32), T.nodes.val[id.val]? = some (.Add a b) →
    G T a → G T b → G T id
  sub : ∀ T, C T → ∀ (id a b : Std.U32), T.nodes.val[id.val]? = some (.Sub a b) →
    G T a → G T b → G T id
  imm : ∀ T, C T → ∀ (id : Std.U32) (c : Std.U64), T.nodes.val[id.val]? = some (.Imm c) → G T id

/-- `x` is good in every admissible later arena of `ar` without overflow. -/
def Later (ar : Arena) (x : Std.U32) : Prop :=
  ∀ T, C T → ar.nodes.val <+: T.nodes.val → ar.overflow = false → G T x

variable {C G}

theorem grows_trans' {a b c : Arena} (h1 : Grows a b) (h2 : Grows b c) : Grows a c := by
  obtain ⟨p1, s1⟩ := h1; obtain ⟨p2, s2⟩ := h2
  exact ⟨p1.trans p2, fun e => s2 (s1 e)⟩

theorem Later.mono {ar ar' : Arena} {x : Std.U32} (h : Later C G ar x) (g : Grows ar ar') :
    Later C G ar' x := by
  obtain ⟨p, s⟩ := g
  intro T hc hT ho
  refine h T hc (p.trans hT) ?_
  cases e : ar.overflow
  · rfl
  · rw [s e] at ho; cases ho

theorem imm_later (cl : Closed C G) {ar ar' : Arena} {c : Std.U64} {id : Std.U32}
    (h : ssa_sym.sym.Arena.imm ar c = ok (id, ar')) : Later C G ar' id := by
  intro T hc hT ho
  unfold ssa_sym.sym.Arena.imm at h
  obtain ⟨hn, -, -⟩ := intern_node h hT ho
  exact cl.imm T hc _ _ hn

theorem fold2_reach (cl : Closed C G) {ar0 out : Arena} {live : alloc.vec.Vec (Std.U32 × Bool)}
    {acc0 accOut : Std.U32} (hm : AllS (Later C G ar0) live.val)
    (h0 : acc0 = ssa_sym.sym.NONE ∨ Later C G ar0 acc0)
    (h : ssa_sym.sym.Arena.rebuild_loop2 ar0 live acc0 0#usize = ok (out, accOut)) :
    Grows ar0 out ∧ (accOut = ssa_sym.sym.NONE ∨ Later C G out accOut) := by
  unfold ssa_sym.sym.Arena.rebuild_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Arena × Std.U32 × Std.Usize) =>
      Grows ar0 x.1 ∧ (x.2.1 = ssa_sym.sym.NONE ∨ Later C G x.1 x.2.1))
    (fun (r : Arena × Std.U32) => Grows ar0 r.1 ∧ (r.2 = ssa_sym.sym.NONE ∨ Later C G r.1 r.2))
    ?_ ?_ _ _ ⟨grows_refl _, h0⟩ h
  · rintro ⟨self, acc, i⟩ x' ⟨hg, hacc⟩ step
    simp only at hg hacc
    unfold ssa_sym.sym.Arena.rebuild_loop2.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨i2, b⟩, h2, step⟩ := (bind_eq_ok _ _ _).mp step
      have hi2 : Later C G ar0 i2 := by
        obtain ⟨h2b, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h2
        have := hm _ (List.getElem_mem h2b); rw [← e2] at this; exact this
      obtain ⟨⟨self1, acc1⟩, hbr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      simp only
      split at hbr
      · okc hbr; exact ⟨hg, hacc⟩
      · split at hbr
        · okc hbr; exact ⟨hg, .inr (hi2.mono hg)⟩
        · rename_i hn
          obtain ⟨⟨acc2, self2⟩, hint, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          okc hbr
          refine ⟨grows_trans' hg (intern_grows hint), .inr fun T hc hT ho => ?_⟩
          obtain ⟨hnode, hpT, ho0⟩ := intern_node hint hT ho
          exact cl.add T hc _ _ _ hnode (hacc.resolve_left hn T hc hpT ho0)
            (hi2.mono hg T hc hpT ho0)
    · okc step
  · rintro ⟨self, acc, i⟩ r ⟨hg, hacc⟩ step
    simp only at hg hacc
    unfold ssa_sym.sym.Arena.rebuild_loop2.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact ⟨hg, hacc⟩

theorem fold3_reach (cl : Closed C G) {ar0 out : Arena} {live : alloc.vec.Vec (Std.U32 × Bool)}
    {acc0 accOut : Std.U32} (hm : AllS (Later C G ar0) live.val)
    (h0 : acc0 = ssa_sym.sym.NONE ∨ Later C G ar0 acc0)
    (h : ssa_sym.sym.Arena.rebuild_loop3 ar0 live acc0 0#usize = ok (out, accOut)) :
    Grows ar0 out ∧ (accOut = ssa_sym.sym.NONE ∨ Later C G out accOut) := by
  unfold ssa_sym.sym.Arena.rebuild_loop3 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Arena × Std.U32 × Std.Usize) =>
      Grows ar0 x.1 ∧ (x.2.1 = ssa_sym.sym.NONE ∨ Later C G x.1 x.2.1))
    (fun (r : Arena × Std.U32) => Grows ar0 r.1 ∧ (r.2 = ssa_sym.sym.NONE ∨ Later C G r.1 r.2))
    ?_ ?_ _ _ ⟨grows_refl _, h0⟩ h
  · rintro ⟨self, acc, i⟩ x' ⟨hg, hacc⟩ step
    simp only at hg hacc
    unfold ssa_sym.sym.Arena.rebuild_loop3.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨i2, b⟩, h2, step⟩ := (bind_eq_ok _ _ _).mp step
      have hi2 : Later C G ar0 i2 := by
        obtain ⟨h2b, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h2
        have := hm _ (List.getElem_mem h2b); rw [← e2] at this; exact this
      obtain ⟨⟨self1, acc1⟩, hbr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      simp only
      split at hbr
      · obtain ⟨⟨self2, base⟩, hb0, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        obtain ⟨⟨acc2, self3⟩, hint, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        okc hbr
        have hbase : Grows self self2 ∧ Later C G self2 base := by
          split at hb0
          · obtain ⟨⟨base1, self4⟩, himm, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
            okc hb0
            exact ⟨imm_grows himm, imm_later cl himm⟩
          · rename_i hn
            okc hb0
            exact ⟨grows_refl _, hacc.resolve_left hn⟩
        obtain ⟨g1, hl⟩ := hbase
        refine ⟨grows_trans' hg (grows_trans' g1 (intern_grows hint)), .inr fun T hc hT ho => ?_⟩
        obtain ⟨hnode, hpT, ho0⟩ := intern_node hint hT ho
        exact cl.sub T hc _ _ _ hnode (hl T hc hpT ho0) (hi2.mono (grows_trans' hg g1) T hc hpT ho0)
      · okc hbr; exact ⟨hg, hacc⟩
    · okc step
  · rintro ⟨self, acc, i⟩ r ⟨hg, hacc⟩ step
    simp only at hg hacc
    unfold ssa_sym.sym.Arena.rebuild_loop3.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact ⟨hg, hacc⟩

/-- **`rebuild` builds only from its terms**: its node is good when the terms are. -/
theorem rebuild_reach (cl : Closed C G) {ar ar' : Arena} {terms terms1 : alloc.vec.Vec (Std.U32 × Bool)}
    {k : Std.U64} {r : Std.U32} (hp : AllP (Later C G ar) terms.val)
    (h : ssa_sym.sym.Arena.rebuild ar terms k = ok (r, ar', terms1)) :
    Grows ar ar' ∧ Later C G ar' r := by
  unfold ssa_sym.sym.Arena.rebuild at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨live, hlive, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨self1, acc⟩, hf2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨self2, acc1⟩, hf3, h⟩ := (bind_eq_ok _ _ _).mp h
  have hm := sort_allS (cancel_allP ht1 hp) hlive
  obtain ⟨g2, a2⟩ := fold2_reach cl hm (.inl rfl) hf2
  obtain ⟨g3, a3⟩ := fold3_reach cl (fun t ht => (hm t ht).mono g2) a2 hf3
  replace h : (if acc1 = ssa_sym.sym.NONE then (do
        let (acc2, self3) ← ssa_sym.sym.Arena.imm self2 k
        ok (acc2, self3, t1))
      else if k = 0#u64 then ok (acc1, self2, t1)
      else (do
        let (c, self3) ← ssa_sym.sym.Arena.imm self2 k
        let (acc2, self4) ← ssa_sym.sym.Arena.intern self3 (BeamcCore.Opt.ssa_sym.sym.Node.Add acc1 c)
        ok (acc2, self4, t1))) = ok (r, ar', terms1) := h
  split at h
  · obtain ⟨⟨acc2, self3⟩, himm, h⟩ := (bind_eq_ok _ _ _).mp h
    okc h
    exact ⟨grows_trans' (grows_trans' g2 g3) (imm_grows himm), imm_later cl himm⟩
  · rename_i hn
    split at h
    · okc h; exact ⟨grows_trans' g2 g3, a3.resolve_left hn⟩
    · obtain ⟨⟨c, self3⟩, himm, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨acc2, self4⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
      okc h
      have gi := imm_grows himm
      refine ⟨grows_trans' (grows_trans' (grows_trans' g2 g3) gi) (intern_grows hint),
        fun T hc hT ho => ?_⟩
      obtain ⟨hnode, hpT, ho3⟩ := intern_node hint hT ho
      exact cl.add T hc _ _ _ hnode ((a3.resolve_left hn).mono gi T hc hpT ho3)
        (imm_later cl himm T hc hpT ho3)

/-- **`Arena::add` builds only from what `a` and `b` reach.** -/
theorem add_reach (cl : Closed C G) {ar ar' : Arena} {a b r : Std.U32} {neg : Bool}
    (hr : ∀ t : Std.U32, (Reaches (wArena ar) a.val t.val ∨ Reaches (wArena ar) b.val t.val) →
      Later C G ar t)
    (h : ssa_sym.sym.Arena.add ar a b neg = ok (r, ar')) : Grows ar ar' ∧ Later C G ar' r := by
  unfold ssa_sym.sym.Arena.add at h
  obtain ⟨⟨b1, terms, k⟩, hfa, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨terms1, k1, ok1⟩, hfb, h⟩ := (bind_eq_ok _ _ _).mp h
  have fa := flatten_reach ar a false _ _ _ hfa
  replace h : (if ok1 then (do
        let (i, self1, _) ← ssa_sym.sym.Arena.rebuild ar terms1 k1
        ok (i, self1))
      else (do
        let n ← if neg then ok (BeamcCore.Opt.ssa_sym.sym.Node.Sub a b)
          else ok (BeamcCore.Opt.ssa_sym.sym.Node.Add a b)
        ssa_sym.sym.Arena.intern ar n)) = ok (r, ar') := h
  split at h
  · obtain ⟨⟨i, self1, t'⟩, hreb, h⟩ := (bind_eq_ok _ _ _).mp h
    okc h
    refine rebuild_reach cl ?_ hreb
    intro t ht
    right
    split at hfb
    · obtain ⟨⟨ok2, terms2, k2⟩, hf2, hfb⟩ := (bind_eq_ok _ _ _).mp hfb
      okc hfb
      rcases flatten_reach ar b neg _ _ _ hf2 t ht with m | m
      · rcases fa t m with m' | m'
        · simp [alloc.vec.Vec.new] at m'
        · exact hr _ (.inl m')
      · exact hr _ (.inr m)
    · okc hfb
      rcases fa t ht with m' | m'
      · simp [alloc.vec.Vec.new] at m'
      · exact hr _ (.inl m')
  · obtain ⟨n, hn', h⟩ := (bind_eq_ok _ _ _).mp h
    refine ⟨intern_grows h, fun T hc hT ho => ?_⟩
    obtain ⟨hnode, hpT, ho0⟩ := intern_node h hT ho
    have la := hr a (.inl .refl) T hc hpT ho0
    have lb := hr b (.inr .refl) T hc hpT ho0
    split at hn'
    · okc hn'; exact cl.sub T hc _ _ _ hnode la lb
    · okc hn'; exact cl.add T hc _ _ _ hnode la lb

/-- The ALU nodes `alu` interns. -/
def AluNode (n : Node) (a b : Std.U32) : Prop :=
  n = .And a b ∨ n = .Or a b ∨ n = .Xor a b ∨ n = .Mul a b

/-- **`Arena::alu` builds only from what `a` and `b` reach.** -/
theorem alu_reach (cl : Closed C G)
    (bin : ∀ T, C T → ∀ (id a b : Std.U32) (n : Node), T.nodes.val[id.val]? = some n → AluNode n a b →
      G T a → G T b → G T id)
    {ar ar' : Arena} {op : beamc_core.mach.AluOp} {a b r : Std.U32}
    (hr : ∀ t : Std.U32, (Reaches (wArena ar) a.val t.val ∨ Reaches (wArena ar) b.val t.val) →
      Later C G ar t)
    (h : ssa_sym.sym.Arena.alu ar op a b = ok (r, ar')) : Grows ar ar' ∧ Later C G ar' r := by
  have la : Later C G ar a := hr a (.inl .refl)
  have lb : Later C G ar b := hr b (.inr .refl)
  have pick : ∀ x y : Std.U32, (if a <= b then ok (a, b) else ok (b, a) : Result _) = ok (x, y) →
      Later C G ar x ∧ Later C G ar y := by
    intro x y e
    rcases BeamcProofs.CertCheck.AddSound.order_pair e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨la, lb⟩
    · exact ⟨lb, la⟩
  have inb : ∀ (n : Node) (x y : Std.U32), AluNode n x y → Later C G ar x → Later C G ar y →
      ssa_sym.sym.Arena.intern ar n = ok (r, ar') → Grows ar ar' ∧ Later C G ar' r := by
    intro n x y hn lx ly hi
    refine ⟨intern_grows hi, fun T hc hT ho => ?_⟩
    obtain ⟨hnode, hpT, ho0⟩ := intern_node hi hT ho
    exact bin T hc _ _ _ _ hnode hn (lx T hc hpT ho0) (ly T hc hpT ho0)
  have imm' : ∀ c, ssa_sym.sym.Arena.imm ar c = ok (r, ar') → Grows ar ar' ∧ Later C G ar' r :=
    fun c hi => ⟨imm_grows hi, imm_later cl hi⟩
  -- `And` / `Or`: equal operands return the operand, otherwise the ordered node
  have idem : ∀ (mk : Std.U32 → Std.U32 → Node), (∀ x y, AluNode (mk x y) x y) →
      ∀ x y : Std.U32, (if a <= b then ok (a, b) else ok (b, a) : Result _) = ok (x, y) →
      (if x = y then ok (x, ar) else ssa_sym.sym.Arena.intern ar (mk x y)) = ok (r, ar') →
      Grows ar ar' ∧ Later C G ar' r := by
    intro mk hmk x y hxy hb
    obtain ⟨lx, ly⟩ := pick x y hxy
    split at hb
    · okc hb; exact ⟨grows_refl _, lx⟩
    · exact inb _ x y (hmk x y) lx ly hb
  unfold ssa_sym.sym.Arena.alu at h
  obtain ⟨ca, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cb, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases op
  case Add => exact add_reach cl hr h
  case Sub => exact add_reach cl hr h
  case And =>
    have hmk : ∀ x y, AluNode (.And x y) x y := fun _ _ => .inl rfl
    cases ca
    · obtain ⟨⟨x, y⟩, hxy, h⟩ := (bind_eq_ok _ _ _).mp h
      exact idem _ hmk x y hxy h
    · cases cb
      · obtain ⟨⟨x, y⟩, hxy, h⟩ := (bind_eq_ok _ _ _).mp h
        exact idem _ hmk x y hxy h
      · obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
        exact imm' _ h
  case Or =>
    have hmk : ∀ x y, AluNode (.Or x y) x y := fun _ _ => .inr (.inl rfl)
    cases ca
    · obtain ⟨⟨x, y⟩, hxy, h⟩ := (bind_eq_ok _ _ _).mp h
      exact idem _ hmk x y hxy h
    · cases cb
      · obtain ⟨⟨x, y⟩, hxy, h⟩ := (bind_eq_ok _ _ _).mp h
        exact idem _ hmk x y hxy h
      · obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
        exact imm' _ h
  case Xor =>
    have build : (if a = b then ssa_sym.sym.Arena.imm ar 0#u64 else (do
          let (x, y) ← (if a <= b then ok (a, b) else ok (b, a) : Result _)
          ssa_sym.sym.Arena.intern ar (.Xor x y))) = ok (r, ar') →
        Grows ar ar' ∧ Later C G ar' r := by
      intro hb
      split at hb
      · exact imm' _ hb
      · obtain ⟨⟨x, y⟩, hxy, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨lx, ly⟩ := pick x y hxy
        exact inb _ x y (.inr (.inr (.inl rfl))) lx ly hb
    cases ca
    · exact build h
    · cases cb
      · exact build h
      · obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
        exact imm' _ h
  case Mul =>
    cases ca
    · obtain ⟨⟨x, y⟩, hxy, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨lx, ly⟩ := pick x y hxy
      exact inb _ x y (.inr (.inr (.inr rfl))) lx ly h
    · cases cb
      · obtain ⟨⟨x, y⟩, hxy, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨lx, ly⟩ := pick x y hxy
        exact inb _ x y (.inr (.inr (.inr rfl))) lx ly h
      · obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
        exact imm' _ h

end Gen

/-! ### `ReachL` is such a predicate -/

section RL

variable (L : Nat → Prop)

/-- The admissible arenas: well formed. -/
def RLC (T : Arena) : Prop := BeamcProofs.SsaSym.W.Arena.WF (wArena T)

/-- Goodness: reaches only `L` value nodes. -/
def RLG (T : Arena) (x : Std.U32) : Prop := ReachL L (wArena T) x.val

theorem rl_node {T : Arena} {id : Std.U32} {n : Node} (hn : T.nodes.val[id.val]? = some n)
    (hd : decodeLeaf n = none) (nv : isValueNode (ofExtracted n) = false)
    (kids : ∀ k ∈ kidsW (ofExtracted n), RLG L T k) : RLG L T id :=
  reachL_node (BeamcProofs.CertCheck.Rebuild.w_plain hn hd) nv kids

theorem rl_closed : Closed RLC (RLG L) where
  add T _ id a b hn ha hb := rl_node L hn (by simp [decodeLeaf]) (by simp [ofExtracted, isValueNode])
    (by intro k hk; simp [ofExtracted, kidsW] at hk; rcases hk with rfl | rfl <;> assumption)
  sub T _ id a b hn ha hb := rl_node L hn (by simp [decodeLeaf]) (by simp [ofExtracted, isValueNode])
    (by intro k hk; simp [ofExtracted, kidsW] at hk; rcases hk with rfl | rfl <;> assumption)
  imm T _ id c hn := rl_node L hn (by simp [decodeLeaf]) (by simp [ofExtracted, isValueNode])
    (by intro k hk; simp [ofExtracted, kidsW] at hk)

theorem rl_bin : ∀ T, RLC T → ∀ (id a b : Std.U32) (n : Node), T.nodes.val[id.val]? = some n →
    AluNode n a b → RLG L T a → RLG L T b → RLG L T id := by
  intro T _ id a b n hn hk ha hb
  rcases hk with rfl | rfl | rfl | rfl <;>
    exact rl_node L hn (by simp [decodeLeaf]) (by simp [ofExtracted, isValueNode])
      (by intro k hk; simp [ofExtracted, kidsW] at hk; rcases hk with rfl | rfl <;> assumption)

/-- An old node reaching only `L` value nodes does so in every later well-formed arena. -/
theorem later_of_reachL {ar : Arena} {x : Std.U32} (hx : x.val < ar.nodes.val.length)
    (h : ReachL L (wArena ar) x.val) : Later RLC (RLG L) ar x := by
  intro T wf hT _
  exact reachL_down (wArena_prefix hT) wf (by simpa [wArena] using hx) h

/-- The `hr` premise of `add_reach` / `alu_reach` from the operands' `ReachL`. -/
theorem reach_later {ar : Arena} {a b : Std.U32} (ha : a.val < ar.nodes.val.length)
    (hb : b.val < ar.nodes.val.length) (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena ar))
    (hra : ReachL L (wArena ar) a.val) (hrb : ReachL L (wArena ar) b.val) :
    ∀ t : Std.U32, (Reaches (wArena ar) a.val t.val ∨ Reaches (wArena ar) b.val t.val) →
      Later RLC (RLG L) ar t := by
  intro t ht
  have hl : ∀ x : Std.U32, x.val < ar.nodes.val.length → Reaches (wArena ar) x.val t.val →
      t.val < ar.nodes.val.length := fun x hx hr => lt_of_le_of_lt (Reaches.le wf hr) hx
  rcases ht with ht | ht
  · exact later_of_reachL L (hl a ha ht) (fun y hy hv => hra y (ht.trans hy) hv)
  · exact later_of_reachL L (hl b hb ht) (fun y hy hv => hrb y (ht.trans hy) hv)

end RL

end BeamcProofs.CertCheck.AddReach
