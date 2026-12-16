import Lean

/-! Transitional (FUNINDEX-DEFAULT-DELETE census, removed in the same PR): the default of the
`funIndex` arguments is `funIndexDefault` (`none`), and a linter reports every application whose
elaborated arguments contain it, at the application's source position. -/

namespace BeamcProofs.FunIndexCensus

/-- `none`, marked: the default of an omitted `funIndex`. -/
@[reducible] def funIndexDefault {α : Type} : Option α := none

open Lean Elab Command

/-- The applications with an argument `funIndexDefault` in one info tree. -/
def censusHits (t : InfoTree) (acc : Array (Syntax × Name)) : Array (Syntax × Name) :=
  t.foldInfo (fun _ info acc =>
    match info with
    | .ofTermInfo ti =>
      let e := ti.expr
      if e.isApp && e.getAppArgs.any (·.isAppOf ``funIndexDefault) then
        match e.getAppFn with
        | .const n _ => acc.push (ti.stx, n)
        | _ => acc
      else acc
    | _ => acc) acc

/-- Reports each application with an argument `funIndexDefault` (an omitted `funIndex`). -/
def censusLinter : Linter where
  run _stx := do
    let trees ← getInfoTrees
    let found := trees.toArray.foldl (fun acc t => censusHits t acc) #[]
    for (stx, n) in found do
      if stx.getPos?.isSome then
        logInfoAt stx m!"FUNINDEX-DEFAULT {n}"

initialize addLinter censusLinter

end BeamcProofs.FunIndexCensus
