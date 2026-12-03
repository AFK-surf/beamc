import BeamcProofs.Opt.FullPassSound.Fold.PrimitiveTransfer
import BeamcProofs.Opt.FullPassSound.ProgramPassUnder

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa

/-- Successful oracle calls satisfy the return classes used by Fold's fact
transfer. The extracted builtin table identifies each contracted function. -/
def BuiltinReturns (atoms : Slice String) : ProgramPassContract :=
  fun runtime => ∀ {intrinsic : ssa.InlineBif} {caller : Nat} {moduleName functionName : U32}
    {arity : Usize} {arguments : List FullVal} {world nextWorld} {value : FullVal},
    opt.fold.inline_bif_of atoms moduleName functionName arity = ok (some intrinsic) →
    arity.val = arguments.length →
    runtime.invokeBif world (BifRequest.at runtime.atoms caller moduleName.val functionName.val arguments) =
      (.returned value, nextWorld) →
    BifFactResult intrinsic value

theorem BuiltinReturns.callBif {atoms : Slice String} {runtime : Runtime World}
    (contract : BuiltinReturns atoms runtime)
    {intrinsic : ssa.InlineBif} {caller : Nat} {moduleName functionName : U32}
    {arity : Usize} {arguments : List FullVal} {before after : Process World} {value : FullVal} {event : Event}
    (builtin : opt.fold.inline_bif_of atoms moduleName functionName arity = ok (some intrinsic))
    (width : arity.val = arguments.length)
    (returns : runtime.callBif before caller moduleName.val functionName.val arguments = (.returned value, after, event)) :
    BifFactResult intrinsic value := by
  have outcomeAt : (runtime.invokeBif before.world
      (BifRequest.at runtime.atoms caller moduleName.val functionName.val arguments)).1 = .returned value :=
    congrArg Prod.fst returns
  cases ran : runtime.invokeBif before.world
      (BifRequest.at runtime.atoms caller moduleName.val functionName.val arguments) with
  | mk outcome world =>
    have observed : outcome = .returned value := (congrArg Prod.fst ran).symm.trans outcomeAt
    exact contract builtin width (observed ▸ ran)

end BeamcProofs.Opt.FullPassSound.Fold
