import BeamcProofs.CertCheck.ArenaFacts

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

end BeamcProofs.CertCheck.AddSound
