import BeamcProofs.Spec.MachSpec
import BeamcProofs.Sim.BeamToSsa.FullTrace

namespace BeamcProofs.Sim.BeamToSsa.FullTrace

open BeamcProofs.Spec FullMachine
open BeamcProofs.Spec.Mach (Obs RedsMachine RedsContract ReductionCertificate QuietRun
  mach_bounded_preemption)

/-- Only scheduler observations end a quiet run. Calls, receives and GC
safepoints may still be present in the trace fragment. -/
def yielded : Event → Bool
  | .evYield => true
  | _ => false

def schedulerObs (tr : Trace) : Option Obs :=
  if tr.any yielded then some .yield else none

def reductionMachine (step : State World → TracedStep (State World))
    (pointId : State World → Nat) (edges : Nat → Nat → Prop)
    (checks : Nat → Prop) : RedsMachine where
  St := State World
  step := fun fromState obs toState =>
    ∃ tr, step fromState = .next tr toState ∧ schedulerObs tr = obs
  pc := pointId
  reds := (·.process.reds)
  edge := edges
  isRedsNode := checks

/-- Reference lowering preserves the entire reduction machine, including quiet
steps that emit observations other than a yield. -/
theorem reductionMachine_simulates (runtime : Runtime World) (p : FullBeam.Program)
    (pointId : State World → Nat) (edges : Nat → Nat → Prop) (checks : Nat → Prop) :
    reductionMachine (FullSsa.step runtime (compile p)) pointId edges checks =
      reductionMachine (FullBeam.step runtime p) pointId edges checks := by
  rw [show FullSsa.step runtime (compile p) = FullBeam.step runtime p from
      funext (step_simulates runtime p)]

/-- A CFG certificate and reduction contract for the source bound every quiet
reference SSA execution by the incoming budget and the acyclic path rank. -/
theorem ssa_bounded_preemption (runtime : Runtime World) (p : FullBeam.Program)
    (pointId : State World → Nat) (edges : Nat → Nat → Prop) (checks : Nat → Prop)
    (rankBound : Nat)
    (cert : ReductionCertificate (reductionMachine (FullBeam.step runtime p) pointId edges checks)
      rankBound)
    (contract : RedsContract (reductionMachine (FullBeam.step runtime p) pointId edges checks))
    {n : Nat} {s s' : State World}
    (run : QuietRun (reductionMachine (FullSsa.step runtime (compile p)) pointId edges checks)
      n s s') :
    n ≤ s.process.reds * (rankBound + 1) + rankBound := by
  have steps : FullSsa.step runtime (compile p) = FullBeam.step runtime p :=
    funext (step_simulates runtime p)
  have runs := congrArg
    (fun step => QuietRun (reductionMachine step pointId edges checks) n s s') steps
  exact mach_bounded_preemption _ rankBound cert contract n s s' (Eq.mp runs run)

end BeamcProofs.Sim.BeamToSsa.FullTrace
