/- Pull the verified CoreSSA ranking through instruction selection and byte addresses. -/
import BeamcProofs.Spec.MachSpec

namespace BeamcProofs.Sim.EndToEnd

open Spec.Mach

/-- Address-level CFG correspondence. Several byte-level groups may implement one source
group. The phase records how many groups can still run before the next source point. -/
structure PhaseProjection (source target : RedsMachine) where
  width : Nat
  positive : 0 < width
  point : Nat → Nat
  phase : Nat → Nat
  bounded : ∀ pc, phase pc < width
  edges : ∀ u v, target.edge u v → ¬ target.isRedsNode u →
    (point u = point v ∧ phase v < phase u) ∨
    (source.edge (point u) (point v) ∧ ¬ source.isRedsNode (point u))

def PhaseProjection.bound {M N : RedsMachine} (h : PhaseProjection M N) (R : Nat) : Nat :=
  h.width * R + (h.width - 1)

noncomputable def PhaseProjection.liftCertificate {M N : RedsMachine} (h : PhaseProjection M N)
    {R : Nat} (c : ReductionCertificate M R) : ReductionCertificate N (h.bound R) := by
  refine ⟨fun pc => h.width * c.rank (h.point pc) + h.phase pc, ?_, ?_⟩
  · intro pc
    have hk := Nat.mul_le_mul_left h.width (c.bounded (h.point pc))
    have hp := h.bounded pc
    unfold PhaseProjection.bound
    omega
  · intro u v he hn
    rcases h.edges u v he hn with ⟨hp, hphase⟩ | ⟨hs, hcharge⟩
    · rw [hp]
      omega
    · have hdec := c.decreasing _ _ hs hcharge
      have hmul := Nat.mul_le_mul_left h.width (show c.rank (h.point v) + 1 ≤ c.rank (h.point u) from hdec)
      simp only [Nat.mul_add, Nat.mul_one] at hmul
      have hp := h.bounded v
      omega


end BeamcProofs.Sim.EndToEnd
