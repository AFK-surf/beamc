import BeamcProofs.Opt.FullPassSound.Trace

namespace BeamcProofs.Opt.FullPassSound

open Spec FullSsa

/-- A primitive copied to another module must leave caller-dependent dispatch
and private record operations in their defining module. -/
def canCopyPrimitive (program : Program) (arity : Nat) : Prim → Bool
  | .callBif modAtom funAtom =>
    !decide (program.atomTable[modAtom]? = some "erlang" ∧
      ((program.atomTable[funAtom]? = some "load_nif" ∧ arity = 2) ∨
       (program.atomTable[funAtom]? = some "apply" ∧ (arity = 2 ∨ arity = 3))))
  | .putRecord .. | .getRecordElements .. => false
  | _ => true

/-- The compile-time test uses linked names. The runtime must agree on the
loader IDs for the test to justify changing the current module. -/
theorem canCopyPrimitive_eval (runtime : Runtime World) (program : Program)
    (linked : program.LoaderAtomsAgree runtime.atoms) (process : Process World)
    (op : Prim) (args : List FullVal) (before after : Nat)
    (allowed : canCopyPrimitive program args.length op = true) :
    op.eval runtime after process args = op.eval runtime before process args := by
  cases op <;> try rfl
  case putRecord => simp [canCopyPrimitive] at allowed
  case getRecordElements => simp [canCopyPrimitive] at allowed
  case callBif modAtom funAtom =>
    have request :
        BifRequest.at runtime.atoms after modAtom funAtom args =
          BifRequest.at runtime.atoms before modAtom funAtom args := by
      apply BifRequest.at_congr
      intro sensitive
      simp only [isCallerModSensitive, Bool.and_eq_true, beq_iff_eq] at sensitive
      obtain ⟨⟨hm, hf⟩, arity⟩ := sensitive
      simp [canCopyPrimitive, hm, hf, linked.1, linked.2, arity] at allowed
    simp only [Prim.eval, Runtime.callBif, request]

end BeamcProofs.Opt.FullPassSound
