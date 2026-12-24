import BeamcProofs.RouteB.Derive.DeriveReplay
import BeamcProofs.RouteB.Checker.MachInv

/-! # The path valuation is a model of the replay's word nodes (B3, for #1753's `J`)

`PathVal (wArena T) E ρ` (P1's path invariant, `MachInv.lean`) fixes one word per node of the
arena `T`, coherent with its structure. Its constant / arithmetic / bitwise / shift / compare
equations are exactly `Sem ρ T` (`WordSem` / `SetSem`), the word model `derive_inv` /
`derive_sound` take. No other premise: the word → value bridge stays `WexpandSound` (for `σ`).
-/

namespace BeamcProofs.RouteB.Derive

open Aeneas Aeneas.Std
open BeamcProofs.RouteB.Checker.MachInv

theorem wArena_get {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {i : Nat}
    {n : BeamcCore.Opt.ssa_sym.sym.Node} (h : ar.nodes.val[i]? = some n) :
    (wArena ar)[i]? = some (ofExtractedLeaf n) := by
  simp [wArena, h]

/-- **`PathVal` ⇒ `Sem`.** -/
theorem sem_of_pathVal {T : BeamcCore.Opt.ssa_sym.sym.Arena} {E : BeamcProofs.SsaSym.W.WEnv}
    {ρ : Nat → BitVec 64} (hp : PathVal (wArena T) E ρ) : Sem ρ T where
  ws :=
    { imm := fun m k e => by
        have := hp.imm _ _ (by rw [wArena_get e]; rfl)
        rw [this, u64_val]; simp
      add := fun i a b e => hp.add i a b (by rw [wArena_get e]; rfl)
      sub := fun i a b e => hp.sub i a b (by rw [wArena_get e]; rfl)
      band := fun i a b e => hp.band i a b (by rw [wArena_get e]; rfl)
      bor := fun i a b e => hp.bor i a b (by rw [wArena_get e]; rfl)
      bxor := fun i a b e => hp.bxor i a b (by rw [wArena_get e]; rfl)
      shift := fun i s a k op e hs => hp.shift i s a k op (by rw [wArena_get e]; rfl) hs }
  ss := fun i c a b cond r e hc hr => hp.setCC i c a b cond r (by rw [wArena_get e]; rfl) hc hr

end BeamcProofs.RouteB.Derive
