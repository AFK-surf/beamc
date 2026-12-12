import BeamcProofs.Sim.MachToIsa.X86Det
import BeamcProofs.Sim.MachToIsa.LocalLayout

/-!
# From a native run to a run within a byte range (`runWithin_of_star`)

The block lemmas of the frame, call, tail and inline runtime sequences (`x86_frameEnter_machEv`,
...) give a `Star` run: some native run reaches the block's end. The native ⇒ `MachEv` direction
needs the run forced: every step starts inside the block's bytes and is the only step from its
state (`RunWithin`, as the local layout's `BlockInX86`). One invariant gives it for any byte
range (lead ruling 12-12 09:09): every state the run steps from has its pc in `[lo, hi)` and does
not decode the NaN case (`X86NanSelfAt`), so `x86LTS` is deterministic there (`x86_step_det`).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach BeamcProofs.DiffFuzz

theorem runWithin_of_star_aux {code : List Std.U8} {lo hi : Nat} {x y : (x86LTS code).St}
    (inside : ∀ u v, Star (x86LTS code) x [] u → (x86LTS code).step u none v →
      Star (x86LTS code) v [] y → lo ≤ X86St.pc u ∧ X86St.pc u < hi ∧ ¬ X86NanSelfAt code u)
    (run : Star (x86LTS code) x [] y) :
    RunWithin (x86LTS code) X86St.pc lo hi x y := by
  generalize hl : ([] : List Obs) = tr at run
  induction run with
  | refl s => exact .refl s
  | @step u u' v e tr hst hrest ih =>
    obtain ⟨rfl, rfl⟩ : e = none ∧ tr = [] := by
      cases e with
      | none => simpa using hl.symm
      | some o => simp at hl
    obtain ⟨hlo, hhi, nonan⟩ := inside u u' (Star.refl u) hst hrest
    refine .step hlo hhi hst (fun e' w h => x86_step_det h hst nonan) ?_
    exact ih (fun a b ha hab hb => inside a b (by simpa using Star.step hst ha) hab hb) rfl

/-- **A quiet native run whose stepping states are inside `[lo, hi)` and outside the NaN case is
a run within `[lo, hi)`.** -/
theorem runWithin_of_star {code : List Std.U8} {lo hi : Nat} {x y : X86St}
    (run : Star (x86LTS code) x [] y)
    (inside : ∀ u v, Star (x86LTS code) x [] u → (x86LTS code).step u none v →
      Star (x86LTS code) v [] y → lo ≤ u.pc ∧ u.pc < hi ∧ ¬ X86NanSelfAt code u) :
    RunWithin (x86LTS code) X86St.pc lo hi x y :=
  runWithin_of_star_aux inside run

end BeamcProofs.Sim
