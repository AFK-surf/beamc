/-
Observable BIF events at a copied call site. The spelling of the fields matches
the effect semantics: callerMod is the call site's current module and modAtom
and funAtom identify the destination.
-/
import BeamcProofs.Opt.InlineSound
import BeamcProofs.Spec.Value

open Aeneas Aeneas.Std

namespace BeamcProofs.Opt.Inline
open BeamcCore.Opt
open BeamcProofs.Spec (Val Outcome)

structure BifEvent (Module : Type) where
  callerMod : Module
  modAtom : Nat
  funAtom : Nat
  args : List Val
  outcome : Outcome

def BifEvent.observe (atoms : Slice String) (event : BifEvent Nat) : BifEvent (Option Nat) :=
  { callerMod := if isLoadNif atoms event.modAtom event.funAtom event.args.length
                  then some event.callerMod else none
    modAtom := event.modAtom
    funAtom := event.funAtom
    args := event.args
    outcome := event.outcome }

/-- At the runtime interface, module-insensitive BIFs depend on their target and arguments.
The runtime state can be included in the partial application of this common semantics. -/
abbrev BifSem := Option Nat → Nat → Nat → List Val → Outcome

def runBif (sem : BifSem) (atoms : Slice String) (callerMod modAtom funAtom : Nat)
    (args : List Val) : BifEvent Nat :=
  let moduleArg := if isLoadNif atoms modAtom funAtom args.length then some callerMod else none
  ⟨callerMod, modAtom, funAtom, args, sem moduleArg modAtom funAtom args⟩

/-- A copied BIF executes with the same runtime arguments and has the same observed
event, including its current module if the target is module-sensitive. This also
applies to resolved calls when the indicated static-site premise holds. -/
theorem observed_bif_execution {atoms : Slice String} {target : BifTarget}
    {source current : ssa.SsaFunction} (sem : BifSem) (args : List Val)
    (hargs : args.length = target.arity)
    (noIndirectLoadNif : target.isCallerModSensitive atoms = true →
      CopiedBif atoms target source current) :
    (runBif sem atoms current.mod_atom.val target.modAtom target.funAtom args).observe atoms =
    (runBif sem atoms source.mod_atom.val target.modAtom target.funAtom args).observe atoms := by
  have h :
      (if isLoadNif atoms target.modAtom target.funAtom args.length then
        some current.mod_atom.val else none) =
      (if isLoadNif atoms target.modAtom target.funAtom args.length then
        some source.mod_atom.val else none) := by
    simpa only [BifTarget.isCallerModSensitive, ← hargs] using
      resolved_caller_module noIndirectLoadNif
  simp only [runBif, BifEvent.observe, h]
  rfl

/-- Specialization to a static BIF, for which the copy derivation supplies the premise. -/
theorem copied_bif_execution {atoms : Slice String} {target : BifTarget}
    {source current : ssa.SsaFunction} (sem : BifSem) (args : List Val)
    (hargs : args.length = target.arity) (copied : CopiedBif atoms target source current) :
    (runBif sem atoms current.mod_atom.val target.modAtom target.funAtom args).observe atoms =
    (runBif sem atoms source.mod_atom.val target.modAtom target.funAtom args).observe atoms :=
  observed_bif_execution sem args hargs (fun _ => copied)

end BeamcProofs.Opt.Inline
