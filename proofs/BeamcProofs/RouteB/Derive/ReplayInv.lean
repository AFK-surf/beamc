import BeamcProofs.RouteB.Derive.DeriveBwd
import BeamcProofs.RouteB.Derive.DeriveRowLit
import BeamcProofs.RouteB.Checker.MachInv
import BeamcProofs.RouteB.Checker.BinaryRule

/-! # The replay's invariant (DECIDE-SOUND (b); B3)

Under a model `ρ` of the replay's final arena `T` (`Sem`, from `PathVal`), a replay state is sound
(`Inv`) when its word domains hold `ρ` (`LitInv`), every value fact it records is true (`σ`), and it
has not derived `⊥`. A row is sound (`RowOk`) when it keeps `Inv` on every arena the final one
grows from; that rows only grow the arena is `RouteB/Checker/DeriveFrame.lean`'s.
-/

namespace BeamcProofs.RouteB.Derive

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim (boolWord)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Cut

/-- `ρ` models the word nodes and compares of the arena `T`. -/
structure Sem (ρ : Nat → BitVec 64) (T : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop where
  ws : WordSem ρ T
  ss : SetSem ρ T

theorem Sem.mono {ρ : Nat → BitVec 64} {ar T : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : Sem ρ T) (p : ar.nodes.val <+: T.nodes.val) : Sem ρ ar where
  ws :=
    { imm := fun m k e => h.ws.imm m k (BeamcProofs.RouteB.Cut.Word.prefix_get p e)
      add := fun i a b e => h.ws.add i a b (BeamcProofs.RouteB.Cut.Word.prefix_get p e)
      sub := fun i a b e => h.ws.sub i a b (BeamcProofs.RouteB.Cut.Word.prefix_get p e)
      band := fun i a b e => h.ws.band i a b (BeamcProofs.RouteB.Cut.Word.prefix_get p e)
      bor := fun i a b e => h.ws.bor i a b (BeamcProofs.RouteB.Cut.Word.prefix_get p e)
      bxor := fun i a b e => h.ws.bxor i a b (BeamcProofs.RouteB.Cut.Word.prefix_get p e)
      shift := fun i s a k op e => h.ws.shift i s a k op (BeamcProofs.RouteB.Cut.Word.prefix_get p e) }
  ss := fun i c a b cond r e => h.ss i c a b cond r (BeamcProofs.RouteB.Cut.Word.prefix_get p e)

theorem wArena_get {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {i : Nat}
    {n : BeamcCore.Opt.ssa_sym.sym.Node} (h : ar.nodes.val[i]? = some n) :
    (wArena ar)[i]? = some (ofExtractedLeaf n) := by
  simp [wArena, h]

/-- **`PathVal` ⇒ `Sem`**: the path valuation models the replay's word nodes. -/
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

/-- Every literal of `Γ` is true under `ρ`. -/
def LitsTrue (ρ : Nat → BitVec 64) (g : certcheck_derive.Gamma) : Prop :=
  ∀ p ∈ g.lits.v.val, ρ p.1.val = boolWord p.2

/-- The replay state invariant. -/
def Inv (ρ : Nat → BitVec 64) (σ : Nat → Bool → Prop) (st : certcheck_derive.St) : Prop :=
  LitInv ρ st ∧ (∀ p ∈ st.vals.val, σ p.1.val p.2) ∧ st.bottom = false

theorem Inv.bad {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop} {st : certcheck_derive.St}
    (h : Inv ρ σ st) (b : Bool) : Inv ρ σ { st with bad := b } := h

/-- A row keeps `Inv` on every arena the replay's final arena `T` grows from. -/
abbrev RowOk (ρ : Nat → BitVec 64) (σ : Nat → Bool → Prop) (g : certcheck_derive.Gamma)
    (T : BeamcCore.Opt.ssa_sym.sym.Arena)
    (f : BeamcCore.Opt.ssa_sym.sym.Arena → certcheck_derive.Gamma → certcheck_derive.St →
      BeamcCore.Opt.certcheck_derive.Step → U64 → Result (BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_derive.St × U64)) :
    Prop :=
  ∀ ar st s w ar' st' w', f ar g st s w = ok (ar', st', w') → Wexpand.Grows ar' T →
    Inv ρ σ st → Inv ρ σ st'

end BeamcProofs.RouteB.Derive
