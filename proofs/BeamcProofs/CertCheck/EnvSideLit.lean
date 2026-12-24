import BeamcProofs.CertCheck.CutContract
import BeamcProofs.RouteB.Checker.SideOf

/-!
# `EnvSide`'s literal half on the cut walk (B3; WEXPAND-SIDE-AT, ALIVE-LIVE's sibling)

`envSide_of_view`: at an environment `E` with the run's constants (`CutCtx.syms`, `WalkEnv`) whose
view reads the constant area, every linked literal's word represents its value. What the composition
gives (`LitFacts`) is about the image alone: `Top/LitAddr.lean`'s `litAddr_lt` and `litAddr_repr`.
The view half (`ViewMem`, and that the view reads the constant area) is a fact of where the epoch
opened.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.CutWalk

open BeamcProofs.SsaSym.W
open BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Cut.Word (EnvSide ViewMem)

variable {World : Type}

/-- **The image's literals** (the composition's: `litAddr_lt`, `litAddr_repr`): only a literal-pool
index has an address, and the word there represents the literal's value in every heap view that reads
the constant area `X.prog.literals`. -/
structure CutCtx.LitFacts (X : CutCtx World) : Prop where
  index : ∀ n, X.linked n → ∃ l : Std.U32, l.val = n
  repr : ∀ (n : Std.U32) a v, X.litAddr n.val = some a → X.link.literal n.val = some v →
    ∀ hv : HeapView, (∀ x w, X.prog.literals x = some w → hv.stable x = some w) → FullRepr hv a v
  /-- LIT-NONIMM: a literal's address is a list or boxed pointer, never an immediate. -/
  ptr : ∀ (n : Std.U32) a, X.litAddr n.val = some a → a &&& 3#64 ≠ 3#64

/-- **`EnvSide` from the view's facts**: the walk's constants, `ViewMem`, and a view that reads the
constant area. -/
theorem envSide_of_view {X : CutCtx World} (lk : X.LinkOk) (lf : X.LitFacts) {E : WEnv}
    (hE : X.syms.Of E) (vm : ViewMem E)
    (sees : ∀ x w, X.prog.literals x = some w → E.view.stable x = some w)
    {V : BeamcProofs.SsaSym.Env} (hV : V.literal = X.link.literal) (hN : V.names = X.names.names) :
    EnvSide X.linked V E where
  view := vm
  lit n v hs hv := by
    obtain ⟨l, rfl⟩ := lf.index n hs
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (show (X.litAddr l.val).isSome = true from hs)
    exact ⟨a, lk.literal hE ha,
      BeamcProofs.RouteB.Cut.Wexpand.fullRepr_lane (lf.repr l a v ha (by rw [← hV]; exact hv) _ sees)⟩
  ptr n hs := by
    obtain ⟨l, rfl⟩ := lf.index n hs
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (show (X.litAddr l.val).isSome = true from hs)
    exact ⟨a, lk.literal hE ha, lf.ptr l a ha⟩
  cmp := by
    rw [hN]
    exact BeamcProofs.RouteB.E2.TermCmp.cmpLaw_of_viewCmp hE.1

end BeamcProofs.CertCheck.CutWalk
