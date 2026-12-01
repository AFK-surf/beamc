import BeamcProofs.Opt.FullPassSound.Trace

namespace BeamcProofs.Opt.FullPassSound

open Spec FullSsa

/-- A primitive copied to another module must leave caller-dependent dispatch
and private record operations in their defining module. -/
def canCopyPrimitive (program : Program) (arity : Nat) : Prim → Bool
  | .callBif modAtom funAtom | .callBitstringSize modAtom funAtom =>
    !program.atomTable.isEmpty &&
    !decide (program.atomTable[modAtom]? = some "erlang" ∧
      ((program.atomTable[funAtom]? = some "load_nif" ∧ arity = 2) ∨
       (program.atomTable[funAtom]? = some "apply" ∧ (arity = 2 ∨ arity = 3))))
  | .putRecord .. | .getRecordElements .. => false
  | _ => true

private theorem canCopyBif_eval (runtime : Runtime World) (program : Program)
    (linked : program.RuntimeLinked runtime) (process : Process World)
    (modAtom funAtom : Nat) (args : List FullVal) (before after : Nat)
    (allowed : canCopyPrimitive program args.length (.callBif modAtom funAtom) = true) :
    Prim.eval runtime after process (.callBif modAtom funAtom) args =
      Prim.eval runtime before process (.callBif modAtom funAtom) args := by
  have names : program.LoaderAtomsAgree runtime.atoms := by
    rcases linked with empty | names
    · simp [canCopyPrimitive, empty] at allowed
    · exact names
  have request :
      BifRequest.at runtime.atoms after modAtom funAtom args =
        BifRequest.at runtime.atoms before modAtom funAtom args := by
    apply BifRequest.at_congr
    intro sensitive
    simp only [isCallerModSensitive, Bool.and_eq_true, beq_iff_eq] at sensitive
    obtain ⟨⟨hm, hf⟩, arity⟩ := sensitive
    simp [canCopyPrimitive, hm, hf, names.1, names.2, arity] at allowed
  simp only [Prim.eval, Runtime.callBif, request]

/-- The compile-time test uses linked names. The runtime must agree on the
loader IDs for the test to justify changing the current module. -/
theorem canCopyPrimitive_eval (runtime : Runtime World) (program : Program)
    (linked : program.RuntimeLinked runtime) (process : Process World)
    (op : Prim) (args : List FullVal) (before after : Nat)
    (allowed : canCopyPrimitive program args.length op = true) :
    op.eval runtime after process args = op.eval runtime before process args := by
  cases op <;> try rfl
  case putRecord => simp [canCopyPrimitive] at allowed
  case getRecordElements => simp [canCopyPrimitive] at allowed
  case callBif modAtom funAtom =>
    exact canCopyBif_eval runtime program linked process modAtom funAtom args before after allowed
  case callBitstringSize modAtom funAtom =>
    simp only [Prim.eval_callBitstringSize]
    apply canCopyBif_eval runtime program linked
    simpa only [bitstringSizeArgs_length, canCopyPrimitive] using allowed

end BeamcProofs.Opt.FullPassSound
