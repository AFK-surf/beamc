/- Discharge fixnum overflow using the extracted arithmetic-fact checker. -/
import BeamcProofs.Spec.SsaSpec
import BeamcProofs.Opt.FactsSound

namespace BeamcProofs.Opt.PassSound

open BeamcProofs.Spec

open Aeneas Aeneas.Std
open BeamcCore.Opt.FactsProofs (gamma VF opInt arith_proven_small_sound)

/-- Use the extracted checker to justify removing a fixnum guard. -/
theorem checked_fixnum {op : Std.U8} {l r f : VF} {x y : Int}
    (h : BeamcCore.Opt.opt.facts.arith_proven_small op l r = Aeneas.Std.Result.ok (some f))
    (hx : gamma l (.int x)) (hy : gamma r (.int y)) : Ssa.fixnum? (opInt op x y) = true := by
  have hh := arith_proven_small_sound op l r
  rw [h, WP.spec_ok] at hh
  obtain ⟨lo, hi, _, h0, _, h1, hv⟩ := hh f rfl
  obtain ⟨hx', hy'⟩ := hv x y hx hy
  simp [Ssa.fixnum?, show fixMin ≤ opInt op x y from h0.trans hx',
    show opInt op x y ≤ fixMax from hy'.trans h1]

end BeamcProofs.Opt.PassSound
