import BeamcProofs.Sim.MachToIsa.X86Det
import BeamcProofs.Sim.MachToIsa.LocalLayout
import BeamcProofs.Sim.MachToIsa.X86Block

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

/-- **One instruction, forced** (`x86_run_one` as a run within the instruction's bytes): outside
the NaN case it is the only step from its state. Multi-instruction block lemmas built from
`x86_run_one` and `Star.trans` give `RunWithin` from this and `RunWithin.trans` /
`RunWithin.mono` (lead ruling 12-12 09:09, the primitive rather than a lift of `Star`). -/
theorem x86_within_one {code : List Std.U8} {s s' : X86St} {bs : List Std.U8} {i : Inst}
    (hf : X86BytesAt code s.pc bs) (hd : decodeX86 (bs.map (·.bv)) = some i)
    (hx : ExecX86 bs.length s i s') (nonan : ¬ X86NanSelf s i) (pos : 0 < bs.length) :
    RunWithin (x86LTS code) X86St.pc s.pc (s.pc + bs.length) s s' :=
  .step (Nat.le_refl _) (by omega) (x86_step hf hd hx)
    (fun _ _ h => x86_step_det h (x86_step hf hd hx) (fun ⟨bs', i', at', d', ns⟩ => by
      obtain ⟨rfl, rfl⟩ := x86_decode_boundary hf hd at' d'
      exact nonan ns))
    (.refl _)

/-- Two runs within adjacent ranges are a run within their union. -/
theorem RunWithin.append {code : List Std.U8} {a b c : Nat} {s1 s2 s3 : X86St}
    (h1 : RunWithin (x86LTS code) X86St.pc a b s1 s2) (h2 : RunWithin (x86LTS code) X86St.pc b c s2 s3)
    (hab : a ≤ b) (hbc : b ≤ c) : RunWithin (x86LTS code) X86St.pc a c s1 s3 :=
  (h1.mono (Nat.le_refl _) hbc).trans (h2.mono hab (Nat.le_refl _))

end BeamcProofs.Sim
