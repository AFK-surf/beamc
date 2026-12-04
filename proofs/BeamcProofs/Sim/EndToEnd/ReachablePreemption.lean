import BeamcProofs.Sim.EndToEnd.OptimizerCharged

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

/-- A monotonically advancing decoded fragment gives a rank on the reachable
byte addresses. Applying it preserves the count of actual ISA instructions. -/
theorem advancing_code_preemption {I : LTS} {reds : RedsBackend I.St} {costs : Nat → Option Nat}
    {inside : Nat → Prop} {limit : Nat}
    (maxPC : ∀ pc, inside pc → pc ≤ limit)
    (advances : ∀ {s t}, inside (reds.pc s) → I.step s none t →
      inside (reds.pc t) ∧ reds.pc s < reds.pc t)
    (positive : ∀ pc cost, costs pc = some cost → 1 ≤ cost)
    (ordinary : ∀ s t, reds.ordinary s t → I.step s none t)
    (debit : ∀ s cost t, reds.check s cost false t → ∃ mid, I.step s none mid ∧ I.step mid none t)
    {n s tr t} (run : EventReductionRun reds costs n s tr t) (entry : inside (reds.pc s))
    (quiet : Event.evYield ∉ tr) :
    n ≤ redsNat (reds.counter s) * (limit + 1) + limit ∧
    ∃ instructions, instructions ≤ 2 * n ∧ InstructionRun I instructions s t := by
  have advancesQuiet {x y} (insideX : inside (reds.pc x))
      (step : (reds.machine costs).step x none y) : inside (reds.pc y) ∧ reds.pc x < reds.pc y := by
    change RedsStep reds costs x none y at step
    generalize same : (none : Option Obs) = event at step
    cases step with
    | ordinary _ move => exact advances insideX (ordinary _ _ move)
    | @check _ cost taken _ check =>
      cases taken
      · obtain ⟨mid, spend, branch⟩ := debit _ cost _ check
        obtain ⟨insideMid, one⟩ := advances insideX spend
        obtain ⟨insideY, two⟩ := advances insideMid branch
        exact ⟨insideY, one.trans two⟩
      · cases same
  let certificate : ReductionCertificate (reachableQuietMachine (reds.machine costs) inside) limit :=
    ⟨fun pc => limit - pc, fun _ => Nat.sub_le _ _, by
      rintro u v ⟨before, after, rfl, rfl, seen, stepped⟩ _
      obtain ⟨within, increasing⟩ := advancesQuiet seen stepped
      have bounded := maxPC (reds.pc after) within
      change limit - reds.pc after < limit - reds.pc before
      omega⟩
  exact ⟨reachable_quiet_bound (fun seen step => (advancesQuiet seen step).1)
    (reds.contract costs positive).toRedsContract certificate (run.quiet quiet) entry,
    reds.expand_quiet costs ordinary debit (run.quiet quiet)⟩

end BeamcProofs.Sim.EndToEnd
