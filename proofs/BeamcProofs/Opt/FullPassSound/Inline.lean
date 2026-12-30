import BeamcProofs.Opt.FullPassSound.Trace

namespace BeamcProofs.Opt.FullPassSound

open Spec FullSsa

/-- A primitive copied to another module must leave caller-dependent dispatch
and private record operations in their defining module. -/
def canCopyPrimitive (program : Program) (arity : Nat) : Prim → Bool
  | .callBif modAtom funAtom | .callSizeBif modAtom funAtom | .callTotalBif modAtom funAtom =>
    !program.atomTable.isEmpty &&
    !decide (program.atomTable[modAtom]? = some "erlang" ∧
      ((program.atomTable[funAtom]? = some "load_nif" ∧ arity = 2) ∨
       (program.atomTable[funAtom]? = some "apply" ∧ (arity = 2 ∨ arity = 3))))
  | .putRecord .. | .getRecordElements .. => false
  | _ => true

/-- The atom ids a builtin call names lie inside the program's atom table. The lifter interns
every atom it emits, so lifted programs satisfy this; it rules out an id past the table that the
runtime uses for a caller-sensitive builtin the program does not mention. -/
def AtomsBelow (n : Nat) : Prim → Prop
  | .callBif modAtom funAtom | .callSizeBif modAtom funAtom | .callTotalBif modAtom funAtom =>
    modAtom < n ∧ funAtom < n
  | _ => True

private theorem canCopyBif_eval (runtime : Runtime World) (program : Program)
    (linked : program.RuntimeLinked runtime) (process : Process World)
    (modAtom funAtom : Nat) (args : List FullVal) (before after : Nat)
    (bounded : modAtom < program.atomTable.length ∧ funAtom < program.atomTable.length)
    (allowed : canCopyPrimitive program args.length (.callBif modAtom funAtom) = true) :
    Prim.eval runtime after process (.callBif modAtom funAtom) args =
      Prim.eval runtime before process (.callBif modAtom funAtom) args := by
  have names : program.LoaderAtomsAgree runtime.atoms := by
    rcases linked with empty | names
    · simp [canCopyPrimitive, empty] at allowed
    · exact names
  have request :
      BifRequest.at runtime.atoms after modAtom funAtom (runtime.bifArgs process modAtom funAtom args) =
        BifRequest.at runtime.atoms before modAtom funAtom
          (runtime.bifArgs process modAtom funAtom args) := by
    apply BifRequest.at_congr
    intro sensitive
    simp only [isCallerModSensitive, Runtime.bifArgs_length, Bool.and_eq_true, beq_iff_eq] at sensitive
    obtain ⟨⟨hm, hf⟩, arity⟩ := sensitive
    subst hm hf
    have erlangAt := names.1.get bounded.1
    have loadNifAt := names.2.get bounded.2
    simp [canCopyPrimitive, erlangAt, loadNifAt, arity] at allowed
  simp only [Prim.eval, Runtime.callBif, Runtime.bifCall, Runtime.bifStep, request]

/-- The compile-time test uses linked names. The runtime must agree on the
loader IDs for the test to justify changing the current module, and the call's atom ids must be
the program's (`AtomsBelow`). -/
theorem canCopyPrimitive_eval (runtime : Runtime World) (program : Program)
    (linked : program.RuntimeLinked runtime) (process : Process World)
    (op : Prim) (args : List FullVal) (before after : Nat)
    (bounded : AtomsBelow program.atomTable.length op)
    (allowed : canCopyPrimitive program args.length op = true) :
    op.eval runtime after process args = op.eval runtime before process args := by
  cases op <;> try rfl
  case putRecord => simp [canCopyPrimitive] at allowed
  case callBif modAtom funAtom =>
    exact canCopyBif_eval runtime program linked process modAtom funAtom args before after bounded
      allowed
  case callTotalBif modAtom funAtom =>
    simp only [Prim.eval_callTotalBif]
    rw [canCopyBif_eval runtime program linked process modAtom funAtom args before after bounded allowed]
  case callSizeBif modAtom funAtom =>
    simp only [Prim.eval_callSizeBif]
    rw [canCopyBif_eval runtime program linked process modAtom funAtom args before after bounded allowed]

end BeamcProofs.Opt.FullPassSound
