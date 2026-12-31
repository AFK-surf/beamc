/-
L1 Ext port: the local successors of a `FullSsa` row (`localTargets`) and a range of rows of one
module (`Region`), the shape the row facts of `programExt` code are stated over.
-/
import BeamcProofs.Spec.FullSsaSpec

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Targets

open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa

/-- The rows `a ≤ pc < b` of module `m`, whose frames may differ on the `fresh` slots. -/
structure Region where
  m : Nat
  a : Nat
  b : Nat
  fresh : Nat → Prop

/-- The local successors of a terminator: where its frame continues. -/
def termTargets (pc : Nat) : Term → List Nat
  | .branch target => [target]
  | .condBr _ yes no => [yes.target, no.target]
  | .installHandler _ target _ => [pc + 1, target]
  | .removeTry _ | .landingPad _ | .finishCatch _ | .checkReductions _ => [pc + 1]
  | .recvWait resume _ | .recvWaitForever resume => [resume, pc + 1]
  | .callDirect _ _ mode | .callWorker _ _ _ mode | .callImport _ _ _ mode
  | .callClosure _ _ mode | .callApply _ _ _ mode =>
    match mode with
    | .tail => []
    | _ => [pc + 1]
  | _ => []

/-- The local successors of a row. -/
def localTargets (pc : Nat) : Block → List Nat
  | .prim body => (pc + 1) :: body.failBlock.toList
  | .control term => termTargets pc term
  | .ext body => body.targets pc ++
      match body with
      | .caughtCall call _ => termTargets pc call
      | _ => []

namespace Region

variable (R : Region)

def InT (t : Nat) : Prop := R.a ≤ t ∧ t < R.b

def In (pt : FullMachine.Point) : Prop := pt.modAtom = R.m ∧ R.InT pt.pc

end Region

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Targets
