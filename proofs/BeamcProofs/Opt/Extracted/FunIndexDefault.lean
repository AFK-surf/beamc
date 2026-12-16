import Lean

/-! Transitional (FUNINDEX-DEFAULT-DELETE census, removed in the same PR): the default of the
`funIndex` arguments is `funIndexDefault` (`none`), and a linter reports every application whose
elaborated arguments contain it, at the application's source position. -/

namespace BeamcProofs.FunIndexCensus

/-- `none`, marked: the default of an omitted `funIndex`. -/
@[reducible] def funIndexDefault {α : Type} : Option α := none

open Lean Elab Command

/-- The functions whose `funIndex` argument has the transitional default. -/
def censusTarget (n : Name) : Bool :=
  n == `BeamcProofs.Opt.Extracted.CoreToFullSsa.Link.mk ||
  (match n with
    | .str _ s => ["programLink", "program", "programExt", "programWith", "closureEntries",
        "moduleCode", "extendedProgram"].contains s
    | _ => false)

/-- The candidate applications of one info tree: a target function applied to arguments. -/
def censusCandidates (t : InfoTree) (acc : Array (ContextInfo × TermInfo)) :
    Array (ContextInfo × TermInfo) :=
  t.foldInfo (fun ctx info acc =>
    match info with
    | .ofTermInfo ti =>
      match ti.expr.getAppFn with
      | .const n _ => if ti.expr.isApp && censusTarget n then acc.push (ctx, ti) else acc
      | _ => acc
    | _ => acc) acc

/-- Reports each application with an argument `funIndexDefault` (an omitted `funIndex`). -/
def censusLinter : Linter where
  run _stx := do
    let trees ← getInfoTrees
    let cands := trees.toArray.foldl (fun acc t => censusCandidates t acc) #[]
    for (ctx, ti) in cands do
      let e ← if ti.expr.hasExprMVar then
          ctx.runMetaM ti.lctx (Meta.instantiateMVars ti.expr)
        else pure ti.expr
      if e.getAppArgs.any (·.isAppOf ``funIndexDefault) && ti.stx.getPos?.isSome then
        logInfoAt ti.stx m!"FUNINDEX-DEFAULT {e.getAppFn.constName!}"

initialize addLinter censusLinter

end BeamcProofs.FunIndexCensus
