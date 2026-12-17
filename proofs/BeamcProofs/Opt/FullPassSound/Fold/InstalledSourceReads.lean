import BeamcProofs.Opt.FullPassSound.Fold.InstalledReads
import BeamcProofs.Opt.FullPassSound.Fold.ScopedReadDefined

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand)

variable {program : Program} {f : ssa.SsaFunction} {base : Nat}
  {code : ReferenceFunctionCode program f base} {runtime : Runtime World}

/-- Operand reads of definitions in scope have a value in the actual source
frame. The frame includes the parameters of its linked entry. -/
def ReferenceReadsDefined (code : ReferenceFunctionCode program f base)
    (runtime : Runtime World) : Prop :=
  ∀ {state : State World} {process : Process World} {args : List FullVal} {callers : List Continuation}
    {id : ssa.ValId},
    ProgramReachable runtime program state →
    ReachableReferenceRun code.cfg runtime program process args callers state →
    ReferenceValueInScope code id state.frame.point.pc →
    ∃ value, (operand code.entry.params.val id).read state.frame.regs = some value

theorem ReferenceReadsDefined.of_installed
    {input : ssa.SsaProgram} {round : opt.facts.Facts}
    (placed : InstalledCodePlacement input f base)
    (resolver : code.resolve = fun _ => none) (link : code.link = CoreToFullSsa.programLink (funIndex := none) input)
    (shapes : FoldEntryShapes input) (rowsFit : f.blocks.val.length < 2 ^ 32)
    (activation : ∀ {state}, ProgramReachable runtime program state →
      Nonempty (InstalledActivation input round runtime program state)) :
    ReferenceReadsDefined code runtime := by
  intro state process args callers id reached history scope
  obtain ⟨active⟩ := activation reached
  obtain ⟨sameFunction, sameBase⟩ := active.same_interval placed history
  subst f
  subst base
  have sameCode := ReferenceFunctionCode.eq_of_link (active.codeResolve.trans resolver.symm)
    (active.codeLink.trans link.symm)
  subst code
  exact scoped_read_defined (active.argumentWidth shapes) rowsFit active.history.run scope

end BeamcProofs.Opt.FullPassSound.Fold
