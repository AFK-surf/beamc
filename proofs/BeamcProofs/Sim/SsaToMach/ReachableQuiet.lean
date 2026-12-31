/- Quiet execution of a reductions machine within a closed set of addresses, and its preemption
bound. Split out of `Sim/EndToEnd/ReachablePreemption.lean` so that the `lower_rt` proofs use it
without the legacy end-to-end chain; the namespace is unchanged. -/
import BeamcProofs.Spec.MachSpec

namespace BeamcProofs.Sim.EndToEnd

open BeamcProofs.Spec
open Mach (LTS Obs QuietRun RedsMachine ReductionCertificate RedsContract)

/-- Quiet execution within a closed set of byte addresses. A certificate on
this subgraph need only account for instructions reachable from entry. -/
def reachableQuietMachine (M : RedsMachine) (inside : Nat → Prop) : RedsMachine where
  St := M.St
  step s event t := inside (M.pc s) ∧ event = none ∧ M.step s event t
  pc := M.pc
  reds := M.reds
  edge u v := ∃ s t, M.pc s = u ∧ M.pc t = v ∧ inside u ∧ M.step s none t
  isRedsNode := M.isRedsNode

private theorem lift_quiet_run {M : RedsMachine} {inside : Nat → Prop}
    (closed : ∀ {s t}, inside (M.pc s) → M.step s none t → inside (M.pc t))
    {n s t} (run : QuietRun M n s t) (entry : inside (M.pc s)) :
    QuietRun (reachableQuietMachine M inside) n s t := by
  induction run with
  | zero => exact .zero _
  | succ head _ ih => exact .succ ⟨entry, rfl, head⟩ (ih (closed entry head))

theorem reachable_quiet_bound {M : RedsMachine} {inside : Nat → Prop} {rankBound : Nat}
    (closed : ∀ {s t}, inside (M.pc s) → M.step s none t → inside (M.pc t))
    (contract : RedsContract M) (certificate : ReductionCertificate (reachableQuietMachine M inside) rankBound)
    {n s t} (run : QuietRun M n s t) (entry : inside (M.pc s)) :
    n ≤ M.reds s * (rankBound + 1) + rankBound := by
  apply Mach.mach_bounded_preemption (reachableQuietMachine M inside) rankBound certificate _ n s t
    (lift_quiet_run (inside := inside) closed run entry)
  constructor
  · rintro _ ev _ ⟨seen, rfl, stepped⟩
    exact ⟨_, _, rfl, rfl, seen, stepped⟩
  · exact fun s t h => contract.atReds s t h.2.2
  · exact fun s t h => contract.notReds s t h.2.2

end BeamcProofs.Sim.EndToEnd
