import BeamcProofs.CertCheck.ArenaOk
import BeamcProofs.CertCheck.PairedVal
import BeamcProofs.CertCheck.LiveWalk
import BeamcProofs.CertCheck.CutInv

/-! # No arena node references a pending `.Fresh` node as a child

`FinishBarrierWalk.cohAtP_repin_fresh` needs:
`∀ (i : Nat) (nd : WNode), (wArena ar)[i]? = some nd → ∀ ch ∈ kidsW nd, ch.val ≠ flag.val`.

For a pending `.Fresh` node `flag` allocated by `paired_results` at the path start:
- Every node existing before `paired_results` has children `< ar3.nodes.val.length ≤ flag.val` (`Arena.WF`).
- Every node appended by `paired_results` is a `.Val` or `.Fresh` leaf (`kidsW = []`).
- Every `ar.intern` of a node whose children are all `≠ flag.val` preserves `NoKid flag.val ar`, and
  if the interned node is not `.Fresh`, its returned id is `≠ flag.val`.
- Every `ar.fresh` appends a `.Fresh` leaf at `ar.nodes.val.length > flag.val`, preserving `NoKid`.
-/

namespace BeamcProofs.CertCheck.PendFresh

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable (kidsW)
open BeamcProofs.CertCheck.Coh (wArena_prefix)
open BeamcProofs.CertCheck.AddSound (Grows prefix_getElem?)
open BeamcProofs.CertCheck.LiveWalk (StateNodeF)

/-- No node in `wArena ar` has `x` as a direct child. -/
def NoKid (x : Nat) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  ∀ (i : Nat) (nd : WNode), (wArena ar)[i]? = some nd → ∀ ch ∈ kidsW nd, ch.val ≠ x

/-- No node in `wArena ar` has `x` as a child, and neither `st` nor `lits` names `x`. -/
def NoKidS (x : Nat) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st : certcheck_mach.MState)
    (lits : certcheck_word.Lits) : Prop :=
  NoKid x ar ∧ ¬ StateNodeF st x ∧ ∀ p ∈ lits.v.val, p.1.val ≠ x

/-- `NoKid` for a predicate `P` on node indices. -/
def NoKidP (P : Nat → Prop) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  ∀ (i : Nat) (nd : WNode), (wArena ar)[i]? = some nd → ∀ ch ∈ kidsW nd, ¬ P ch.val

theorem NoKidP.at {P : Nat → Prop} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : NoKidP P ar) {x : Nat} (hx : P x) : NoKid x ar :=
  fun i nd hnd ch hch heq => h i nd hnd ch hch (heq ▸ hx)

/-- `intern` either leaves `nodes` unchanged (dedup hit or overflow) or appends `[n]`. -/
theorem intern_nodes_eq_or_push {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {n : BeamcCore.Opt.ssa_sym.sym.Node} {id : U32}
    (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar')) :
    ar'.nodes.val = ar.nodes.val ∨ ar'.nodes.val = ar.nodes.val ++ [n] := by
  unfold ssa_sym.sym.Arena.intern at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨self1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
  have keep : self1.nodes = ar.nodes := by
    split at hs1
    · exact (BeamcProofs.CertCheck.ArenaOk.grow_frame hs1).1
    · cases Result.ok_injective hs1; rfl
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨slot1, found⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  change (if (found != ssa_sym.sym.NONE) = true then ok (found, self1) else _) = ok (id, ar') at h
  split at h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact .inl (by rw [keep])
  · obtain ⟨i8, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact .inl (by rw [keep])
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact .inr (by
        show v.val = ar.nodes.val ++ [n]
        rw [BeamcProofs.CertCheck.ArenaOk.vec_push_val hv, keep])

/-- `intern` preserves `NoKid` when the new node's children are all `≠ x`. -/
theorem intern_noKid {x : Nat} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {n : BeamcCore.Opt.ssa_sym.sym.Node} {id : U32}
    (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar'))
    (nk : NoKid x ar)
    (hk : ∀ ch ∈ kidsW (BeamcProofs.SsaSym.W.ofExtractedLeaf n), ch.val ≠ x) :
    NoKid x ar' := by
  intro i nd hnd ch hch
  rcases intern_nodes_eq_or_push h with heq | hpush
  · have hnd' : (wArena ar)[i]? = some nd := by
      unfold wArena at hnd ⊢
      rwa [heq] at hnd
    exact nk i nd hnd' ch hch
  · unfold wArena at hnd
    rw [hpush, List.map_append, List.map_singleton] at hnd
    by_cases hlt : i < (ar.nodes.val.map BeamcProofs.SsaSym.W.ofExtractedLeaf).length
    · rw [List.getElem?_append_left hlt] at hnd
      exact nk i nd hnd ch hch
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hnd
      simp only [List.getElem?_cons] at hnd
      split at hnd
      · simp only [Option.some.injEq] at hnd
        subst hnd
        exact hk ch hch
      · cases hnd

/-- `intern` of a non-`.Fresh` node never returns an existing `.Fresh` node's id. -/
theorem intern_ne_fresh {x : Nat} {kf : U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {n : BeamcCore.Opt.ssa_sym.sym.Node} {id : U32}
    (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar'))
    (noOvf : ar'.overflow = false)
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hn : ∀ k, n ≠ .Fresh k) :
    id.val ≠ x := by
  intro heq
  obtain ⟨pre, named, -⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok h
  rcases named with ho | hnd
  · rw [noOvf] at ho; cases ho
  · rw [heq] at hnd
    have hfr' := prefix_getElem? pre hfr
    rw [hfr'] at hnd
    simp only [Option.some.injEq] at hnd
    exact hn kf hnd.symm

end BeamcProofs.CertCheck.PendFresh
