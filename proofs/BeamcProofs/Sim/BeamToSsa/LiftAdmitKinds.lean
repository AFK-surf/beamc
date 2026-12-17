import BeamcProofs.Sim.BeamToSsa.LiftGuard

/-! **The source kinds admitted opcodes lower to (C3 design 12-15, D r1).** Constructors, not
opcodes: an opcode is admitted (`LiftAdmit.admittedSpecs`) when it lowers to exactly one of these
(`LiftHopF0Lowered.lowers_all`). The Level-1 lemmas over them (one `cases` each) are in
`Top/LiftAdmitSource.lean`. A new kind adds one constructor here and one case in each Level-1 lemma. Kept apart from `LiftAdmit` so the emitter proofs, which import the
table, do not import `LiftGuard`. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftAdmitKinds

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim.BeamToSsa

/-- Primitives admitted in `exec`: `move`, `gcSafepoint`, and the test predicates (a type test,
an exact or ordered comparison: they pass or fail, and write nothing). Record / map prims join
here. -/
inductive AdmittedPrim : Prim → Prop
  | move : AdmittedPrim .move
  | gcSafepoint (w : Nat) : AdmittedPrim (.gcSafepoint w)
  | nilFill (count : Nat) : AdmittedPrim (.nilFill count)
  | typeTest (test : TypeTest) : AdmittedPrim (.typeTest test)
  | requireExact : AdmittedPrim .requireExact
  | requireComparison (kind : Comparison) (names : List String) :
      AdmittedPrim (.requireComparison kind names)

/-- Failure targets admitted in `exec`: none, or a fail label (a test's). -/
inductive FailOk : Option Nat → Prop
  | noFail : FailOk none
  | label (pc : Nat) : FailOk (some pc)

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
  /-- `make_fun3` (FunT switch): its closure identity is renamed by closure-name canonicalization
  (`LiftSourceNames.canonicalPrimitive`), so the fetched image is a `makeFun` of the canonical id. -/
  | makeFun (r : FunRef) (srcs : List FullBeam.Src) (dsts : List Nat) :
      AdmittedSource (.reference (.exec (.makeFun r) srcs dsts none))
  /-- `is_function` / `is_function2` (FunT switch): a type test that branches to its fail label. -/
  | typeTest (t : TypeTest) (srcs : List FullBeam.Src) (pc : Nat) :
      AdmittedSource (.reference (.exec (.typeTest t) srcs [] (some pc)))
  /-- `call_fun` / `call_fun2` (FunT switch): a non-tail closure call; the closure tail fold may
  turn it into `tailClosure`. -/
  | callFun (fn : FullBeam.Src) (args : List FullBeam.Src) :
      AdmittedSource (.reference (.callFun fn args (.keep 0)))

/-- What the folded source fetches at an admitted instruction: an admitted kind, a folded closure
tail call, or a closure the name table does not resolve (`missingClosure`, stuck). -/
inductive AdmittedFetched : LiftGuard.SourceInstruction → Prop
  | source {si : LiftGuard.SourceInstruction} (h : AdmittedSource si) : AdmittedFetched si
  | tailClosure (fn : FullBeam.Src) (args : List FullBeam.Src) : AdmittedFetched (.tailClosure fn args)
  | missingClosure : AdmittedFetched .missingClosure

end BeamcProofs.Sim.BeamToSsa.LiftAdmitKinds
