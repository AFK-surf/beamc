import BeamcProofs.RouteB.Checker.JustifiesFrame

/-!
# `kcrawl`: the frame crawler of the checker's walk (LV)

`JustifiesFrame.jcrawl`, with binds that return the arena field by field.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.SrcFrame

open BeamcProofs.RouteB.Checker.ArenaFrame
open BeamcProofs.RouteB.Checker.JustifiesFrame

/-- A bind whose first part returns the arena field by field. -/
theorem gt_bind_rec {γ β : Type} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {m : Result (alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node × alloc.vec.Vec Std.U32 × Std.U32 ×
      Bool × γ)}
    {k : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node × alloc.vec.Vec Std.U32 × Std.U32 × Bool × γ →
      Result β} {g2 : β → BeamcCore.Opt.ssa_sym.sym.Arena}
    (hm : GT ar m (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩))
    (hk : ∀ x, m = ok x → GT ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩ (k x) g2) : GT ar (Std.bind m k) g2 :=
  gt_bind hm hk

syntax "kcrawl" : tactic

set_option hygiene false in
/-- `jcrawl`, with binds that return the arena field by field. -/
macro_rules
  | `(tactic| kcrawl) => `(tactic| repeat' (first
    | (jhead Result.ok; exact gt_ok (Fr.refl _))
    | (jhead ite; apply gt_ite <;> intro hc <;> (try subst hc) <;> (try contradiction))
    | gsplitxx
    | jcasesdiscr
    | jcasespair
    | jknown
    | (jbind; refine gt_bind ?hm (fun xx _ => ?_); case hm => jknown)
    | (jbind; refine gt_bind_fst ?hm (fun xx _ => ?_); case hm => (kcrawl; done))
    | (jbind; refine gt_bind_snd ?hm (fun xx _ => ?_); case hm => (kcrawl; done))
    | (jbind; refine gt_bind_snd1 ?hm (fun xx _ => ?_); case hm => (kcrawl; done))
    | (jbind; refine gt_bind_rec ?hm (fun xx _ => ?_); case hm => (kcrawl; done))
    | (jbind; refine gt_bind_pure (fun xx _ => ?_))
    | (simp only [uncurry_apply_pair])
    | split
    | dsimp only))

end BeamcProofs.RouteB.Checker.SrcFrame
