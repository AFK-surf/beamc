import BeamcProofs.Opt.FullPassSound.Shared.ReferenceTables

namespace BeamcProofs.Opt.FullPassSound.Dce

open BeamcCore.Opt

private def sameClosureCountAt (source target : ssa.SsaProgram) (index : Nat) : Bool :=
  match source.functions.val[index]? with
  | some f =>
    if f.id.val = index then
      match f.conv with
      | .Boxed =>
        (referenceCaptureCounts target).lookup index == (referenceCaptureCounts source).lookup index
      | .UnboxedWorker => true
    else true
  | none => true

/-- The reference bridge recovers local closure signatures from the first
`MakeFun` at a valid boxed function identity. A deletion may remove the last
declaration, so compare the actual optimized arena to the original. -/
def checkClosureDeclarations (source target : ssa.SsaProgram) : Bool :=
  (List.range source.functions.val.length).all (sameClosureCountAt source target)

theorem checked_closure_count {source target : ssa.SsaProgram}
    (check : checkClosureDeclarations source target = true) {index : Nat} {f : ssa.SsaFunction}
    (found : source.functions.val[index]? = some f) (named : f.id.val = index)
    (boxed : f.conv = .Boxed) :
    (referenceCaptureCounts target).lookup index = (referenceCaptureCounts source).lookup index := by
  have inRange := (List.getElem?_eq_some_iff.mp found).1
  have atIndex := List.all_eq_true.mp check index (List.mem_range.mpr inRange)
  simpa [sameClosureCountAt, found, named, boxed] using atIndex

end BeamcProofs.Opt.FullPassSound.Dce
