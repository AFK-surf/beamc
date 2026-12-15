import BeamcProofs.Sim.BeamToSsa.LiftGuard

/-! **The source kinds admitted opcodes lower to (C3 design 12-15, D r1).** Constructors, not
opcodes: an opcode is admitted (`LiftAdmit.admittedSpecs`) when it lowers to exactly one of these
(`LiftHopF0Lowered.lowers_all`). The Level-1 lemmas over them (one `cases` each) are in
`Top/LiftAdmitSource.lean`. A new kind (`callApply`, `callFun`) adds one constructor here and one
case in each Level-1 lemma. Kept apart from `LiftAdmit` so the emitter proofs, which import the
table, do not import `LiftGuard`. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftAdmitKinds

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim.BeamToSsa

/-- Primitives admitted in `exec`: today `move` and `gcSafepoint`. Record / map prims join here. -/
inductive AdmittedPrim : Prim → Prop
  | move : AdmittedPrim .move
  | gcSafepoint (w : Nat) : AdmittedPrim (.gcSafepoint w)

/-- Failure targets admitted in `exec`: none, or a failure jump to any pc (the record operations
with a failure label, `get_record_elements` and `put_record` / `get_record_field` with a nonzero
label). That the target block exists is not stated here (no context): each opcode's `placed` case
proves it on the continuing branch (the lifter's `trampoline` / `block_of_label`). -/
inductive FailOk : Option Nat → Prop
  | noFail : FailOk none
  | fail (pc : Nat) : FailOk (some pc)

/-- The source instructions an admitted opcode may lower to. -/
inductive AdmittedSource : LiftGuard.SourceInstruction → Prop
  | jump (pc : Nat) : AdmittedSource (.reference (.jump pc))
  | raiseFunctionClause :
      AdmittedSource (.reference (.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)))
  | ret (r : Nat) : AdmittedSource (.reference (.ret (.reg r)))
  | exec (p : Prim) (srcs : List FullBeam.Src) (dsts : List Nat) (fail : Option Nat)
      (h : AdmittedPrim p) (hf : FailOk fail) : AdmittedSource (.reference (.exec p srcs dsts fail))
  | callExtTail (m f : Nat) (args : List FullBeam.Src) :
      AdmittedSource (.reference (.callExt m f args .tail))
  | callLocal (spc : Nat) (args : List FullBeam.Src) (mode : CallMode) (h : mode = .tail ∨ mode = .keep 0) :
      AdmittedSource (.reference (.callLocal spc args mode))

end BeamcProofs.Sim.BeamToSsa.LiftAdmitKinds
