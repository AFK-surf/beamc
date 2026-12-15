import BeamcProofs.CertCheck.AddSound
import BeamcProofs.CertCheck.Live
import BeamcProofs.CertCheck.Rebuild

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

local macro "okc " h:ident : tactic =>
  `(tactic| (have e := Result.ok_injective $h; subst e))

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

end BeamcProofs.CertCheck.AddReach
