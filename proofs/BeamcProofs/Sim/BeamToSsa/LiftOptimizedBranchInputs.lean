import BeamcProofs.Spec.FullMachine

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchNative

open Spec FullMachine

def argument (hit : Bool) : FullVal := .int (if hit then 0 else 1)
def answer (hit : Bool) : Int := if hit then 7 else 9

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchNative
