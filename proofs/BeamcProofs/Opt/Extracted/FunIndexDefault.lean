import Lean

/-! Transitional (FUNINDEX-DEFAULT-DELETE census, removed in the same PR): the default of the
`funIndex` arguments is `funIndexDefault` (`none`), and a linter reports every application whose
elaborated arguments contain it, at the application's source position. -/

namespace BeamcProofs.FunIndexCensus

/-- `none`, marked: the default of an omitted `funIndex`. -/
@[reducible] def funIndexDefault {α : Type} : Option α := none

open Lean Elab Command in
/-- Reports each application with an argument `funIndexDefault` (an omitted `funIndex`). -/
def censusLinter : Linter where
  run _stx := do
    let trees ← getInfoTrees
    let mut found : Array (Syntax × Name) := #[]
    for t in trees.toArray do
      found ← t.foldInfo (init := found) fun _ info acc =>
        match info with
        | .ofTermInfo ti =>
          let e := ti.expr
          if e.isApp && e.getAppArgs.any (·.isAppOf ``funIndexDefault) then
            match e.getAppFn with
            | .const n _ => acc.push (ti.stx, n)
            | _ => acc
          else acc
        | _ => acc
    for (stx, n) in found do
      if stx.getPos?.isSome then
        logInfoAt stx m!"FUNINDEX-DEFAULT {n}"

initialize addLinter censusLinter

end BeamcProofs.FunIndexCensus
