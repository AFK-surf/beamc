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

end BeamcProofs.CertCheck.AddReach
