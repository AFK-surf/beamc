import BeamcProofs.CertCheck.WalkGcStep
import BeamcProofs.CertCheck.PendPin

/-! # Pending paired results stay out of the state (LV, BAR-RES-REPR `PendOK`)

`PendPin.PendFree ps lits a` (P4's definition, `PendPin.lean`): no node the state of `a` names, and no literal, reaches a pending paired
result (`PendPin.Pend ps`). It is `LiveWalk.Cov` / `LitsRL` at the predicate `¬ Pend ps`: the cover
lemmas (`cov_subst`, `cov_applyWrites`, `cov_writeVal`, `cov_branchFacts`, `cov_collect`) hold for
any predicate, so the walk keeps it without tracking the environment's liveness.

At a collection it gives P1's `WalkGcStep.PendOK` (`pendOK_of_pendFree`): a pending result is a
`Val` leaf, so a state node reaching it would be one (it reaches itself).
-/

namespace BeamcProofs.CertCheck.PendFree

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.PendPin

/-- A `Val` leaf is a value node of the word arena. -/
theorem val_isValue {ar : Arena} {y : Nat} {k : U32}
    (hk : ar.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val k)) :
    ((wArena ar)[y]?.any isValueNode) = true := by
  rw [BeamcProofs.CertCheck.SegStep.wArena_plain hk (by simp [decodeLeaf])]
  simp [ofExtracted, isValueNode]

/-- A node `RL`-covered by `L` in an arena with `Facts`-like bounds reaches only `L` value nodes there. -/
theorem reachL_here {L : Nat → Prop} {ar : Arena} {x : Nat}
    (h : BeamcProofs.CertCheck.LiveWalk.RL L ar x) (no : ar.overflow = false)
    (sm : ar.nodes.val.length ≤ 4294967295) (wf : Arena.WF (wArena ar)) :
    BeamcProofs.CertCheck.LiveStep.ReachL L (wArena ar) x :=
  h ar (BeamcProofs.CertCheck.AddSound.grows_refl ar) no sm wf

/-- **`PendOK` from `PendFree`** at a collection (base `(ar1, st1)`, collected state `st'`), the
pending results being `Val` leaves (`pendVal`, the pairing interns them at the path start). -/
theorem pendOK_of_pendFree {ps : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar1 : Arena} {st1 st' : MState} (fa : BeamcProofs.CertCheck.Walk.Facts ar1)
    (p1 : PendFree ps lits (ar1, st1))
    (c' : BeamcProofs.CertCheck.LiveWalk.Cov (fun i => ¬ Pend ps i) ar1 st')
    (hcs : ∀ b ∈ st'.ctx_slots.val, (∃ k, ar1.nodes.val[b.val]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val k)) →
      ¬ Pend ps b.val)
    (pendVal : ∀ y, Pend ps y → (∃ k, ar1.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val k)) ∨
      ∃ j, ar1.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh j)) :
    BeamcProofs.CertCheck.WalkGcStep.PendOK (Pend ps) lits ar1 st1 st' := by
  obtain ⟨wf, -, no, sm, -⟩ := fa
  intro y hy
  rcases pendVal y hy with ⟨k, hk⟩ | ⟨j, hj⟩
  · have hv := val_isValue hk
    refine ⟨.inl ⟨k, hk⟩, fun _ => ⟨fun hs => ?_, fun hs => ?_, fun b hb h => hcs b hb (h ▸ ⟨k, hk⟩) (h ▸ hy), fun p hp hr => ?_⟩⟩
    · exact reachL_here (p1.1 y hs) no sm wf y Relation.ReflTransGen.refl hv hy
    · exact reachL_here (c' y hs) no sm wf y Relation.ReflTransGen.refl hv hy
    · exact reachL_here (p1.2.1 p hp) no sm wf y hr hv hy
  · exact ⟨.inr ⟨j, hj⟩, fun ⟨_, hk⟩ => by rw [hj] at hk; cases hk⟩

end BeamcProofs.CertCheck.PendFree
