/-
PLACEHOLDER mirror of G7's `LiftAdmitKinds.lean` (feat/g7-admit-l0 `00cd7534`), so B builds before A
is pushed. Dropped when B is rebased onto A.
-/
import BeamcProofs.Sim.BeamToSsa.LiftGuard

namespace BeamcProofs.Sim.BeamToSsa.LiftAdmitKinds

open BeamcProofs.Spec FullMachine

inductive AdmittedPrim : Prim → Prop
  | move : AdmittedPrim .move
  | gcSafepoint (w : Nat) : AdmittedPrim (.gcSafepoint w)

inductive FailOk : Option Nat → Prop
  | noFail : FailOk none

inductive AdmittedSource : LiftGuard.SourceInstruction → Prop
  | jump (pc : Nat) : AdmittedSource (.reference (.jump pc))
  | raiseFunctionClause :
      AdmittedSource (.reference (.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)))
  | ret (r : Nat) : AdmittedSource (.reference (.ret (.reg r)))
  | exec (p : Prim) (srcs : List FullBeam.Src) (dsts : List Nat) (fail : Option Nat)
      (h : AdmittedPrim p) (hf : FailOk fail) : AdmittedSource (.reference (.exec p srcs dsts fail))
  | callExtTail (m f : Nat) (args : List FullBeam.Src) :
      AdmittedSource (.reference (.callExt m f args .tail))
  | callLocal (spc : Nat) (args : List FullBeam.Src) (mode : CallMode)
      (h : mode = .tail ∨ mode = .keep 0) : AdmittedSource (.reference (.callLocal spc args mode))

end BeamcProofs.Sim.BeamToSsa.LiftAdmitKinds
