import BeamcProofs.Sim.BeamToSsa.LiftSsaExt
import BeamcProofs.Opt.Extracted.EscapeProjection

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftSsaExt

open Aeneas.Std BeamcCore.Opt Lean
open Spec FullMachine
open BeamcProofs.Opt.Extracted
open EscapeFlags

local macro "liftLowering " field:ident : term =>
  pure (mkIdent (mkPrivateNameCore `BeamcProofs.Sim.BeamToSsa.LiftSsaExt
    (`BeamcProofs.Sim.BeamToSsa.LiftSsaExt ++ field.getId)))

local macro "unfold_lift " field:ident : tactic =>
  let actual := mkIdent (mkPrivateNameCore `BeamcProofs.Sim.BeamToSsa.LiftSsaExt
    (`BeamcProofs.Sim.BeamToSsa.LiftSsaExt ++ field.getId))
  `(tactic| unfold $actual:ident)

private theorem header_projection {left right : List ssa.SsaInstr}
    (rows : List.Forall₂ SameOperands left right) :
    (afterReductionHeader left).map clear = (afterReductionHeader right).map clear := by
  have strip (body : List ssa.SsaInstr) :
      (afterReductionHeader body).map clear = afterReductionHeader (body.map clear) := by
    unfold afterReductionHeader
    induction body with
    | nil => rfl
    | cons first rest ih =>
      have same : isRuntimeCheck (clear first) = isRuntimeCheck first := by cases first <;> rfl
      rw [List.map_cons, List.dropWhile_cons, List.dropWhile_cons, same]
      cases isRuntimeCheck first
      · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
      · simp only [↓reduceIte]; exact ih
  have mapped : left.map clear = right.map clear := by
    induction rows with
    | nil => rfl
    | cons same _ ih =>
      change clear _ = clear _ at same
      simp only [List.map_cons, same, ih]
  rw [strip, strip, mapped]

/-- The landing decoder observes only the opcode and exception edge of the
first instruction after an optional reduction check. -/
private theorem handlerAt_clear (f : ssa.SsaFunction) (edge : ssa.BlockId) :
    handlerAt f edge = (do
      let row ← f.blocks.val[edge.val]?
      match (afterReductionHeader row.instrs.val).map clear with
      | .Prim _ .CatchValue _ none :: _ => some .catchHandler
      | .Prim _ .GetException _ none :: _ => some .tryHandler
      | [] => do
        let .Jump dst _ := row.term | none
        let pad ← f.blocks.val[dst.val]?
        match (afterReductionHeader pad.instrs.val).map clear with
        | .Prim _ .GetException _ none :: _ => some .tryHandler
        | _ => none
      | _ => none) := by
  unfold handlerAt
  cases found : f.blocks.val[edge.val]? with
  | none => rfl
  | some row =>
    dsimp only [Bind.bind, Option.bind]
    cases body : afterReductionHeader row.instrs.val with
    | cons first rest =>
      cases first <;> try rfl
      case Prim dsts op args failure => cases op <;> cases failure <;> rfl
    | nil =>
      cases row.term <;> try rfl
      case Jump dst args =>
        change Option.bind (f.blocks.val[dst.val]?) _ = Option.bind (f.blocks.val[dst.val]?) _
        congr 1
        funext pad
        cases afterReductionHeader pad.instrs.val with
        | nil => rfl
        | cons first rest =>
          cases first <;> try rfl
          case Prim dsts op args failure => cases op <;> cases failure <;> rfl

private theorem handler_projection {f g : ssa.SsaFunction} (rows : FunctionRows SameOperands f g)
    (edge : ssa.BlockId) : handlerAt f edge = handlerAt g edge := by
  have atEdge := rows.block_pair edge.val
  rw [handlerAt_clear, handlerAt_clear]
  cases left : f.blocks.val[edge.val]? <;> cases right : g.blocks.val[edge.val]? <;>
    simp only [left, right] at atEdge
  case none.none => rfl
  case some.some before after =>
    have term := congrArg ssa.SsaBlock.term atEdge.1
    change after.term = before.term at term
    dsimp only [Bind.bind, Option.bind]
    rw [header_projection atEdge.2, term]
    cases (afterReductionHeader after.instrs.val).map clear with
    | cons first rest =>
      cases first <;> try rfl
      case Prim dsts op args failure => cases op <;> cases failure <;> rfl
    | nil =>
      cases before.term <;> try rfl
      case Jump dst args =>
        change Option.bind (f.blocks.val[dst.val]?) _ = Option.bind (g.blocks.val[dst.val]?) _
        have atPad := rows.block_pair dst.val
        cases leftPad : f.blocks.val[dst.val]? <;> cases rightPad : g.blocks.val[dst.val]? <;>
          simp only [leftPad, rightPad] at atPad
        case none.none => rfl
        case some.some old new =>
          dsimp only [Option.bind]
          rw [header_projection atPad.2]

private theorem target_projection {f g : ssa.SsaFunction} (rows : FunctionRows SameOperands f g)
    (base : Nat) : exceptionTarget f base = exceptionTarget g base := by
  funext edge
  simp only [exceptionTarget, handler_projection rows, rows.pc]

private theorem primitive_block_projection {f g : ssa.SsaFunction} (rows : FunctionRows SameOperands f g)
    (base : Nat) (op : Primitive) (args : List FullSsa.Operand) (writes : List Nat)
    (raw : Option ssa.BlockId) (lowered : Option Nat) :
    (liftLowering primitiveBlock) f base op args writes raw lowered =
      (liftLowering primitiveBlock) g base op args writes raw lowered := by
  unfold_lift primitiveBlock
  rw [target_projection rows base]

/-- Clearing flags keeps every `-nifs` query's stub arguments (`nifArgs`): row by row the same
terminators and, `clear` touching only `MakeTuple` and `Send`, the same query rows. -/
theorem nifArgs_flag_projection {f g : ssa.SsaFunction} (rows : FunctionRows SameOperands f g) :
    ∀ d, CoreToFullSsa.nifArgs g d = CoreToFullSsa.nifArgs f d := by
  have query : ∀ d (a b : ssa.SsaInstr), SameOperands a b →
      CoreToFullSsa.isNifQuery d b = CoreToFullSsa.isNifQuery d a := by
    intro d a b same
    have ca : CoreToFullSsa.isNifQuery d (clear a) = CoreToFullSsa.isNifQuery d a := by cases a <;> rfl
    have cb : CoreToFullSsa.isNifQuery d (clear b) = CoreToFullSsa.isNifQuery d b := by cases b <;> rfl
    rw [← ca, ← cb, show clear a = clear b from same]
  have anyEq : ∀ d {l l' : List ssa.SsaInstr}, List.Forall₂ SameOperands l l' →
      l'.any (CoreToFullSsa.isNifQuery d) = l.any (CoreToFullSsa.isNifQuery d) := by
    intro d l l' r
    induction r with
    | nil => rfl
    | cons same _ ih => simp only [List.any_cons, query d _ _ same, ih]
  have blockAt : ∀ k (h1 : k < f.blocks.val.length) (h2 : k < g.blocks.val.length),
      BlockRows SameOperands f.blocks.val[k] g.blocks.val[k] :=
    fun k h1 h2 => List.forall₂_iff_get.mp rows.2 |>.2 k h1 h2
  refine CoreToFullSsa.nifArgs_congr rows.2.length_eq.symm (fun d k h1 h2 => ?_) (fun k h1 h2 => ?_)
  · obtain ⟨_, instrs⟩ := blockAt k h1 h2
    exact anyEq d instrs
  · obtain ⟨shape, _⟩ := blockAt k h1 h2
    rw [shape]

/-- Clearing reuse and transfer flags leaves even caught calls and exception
landing rows unchanged in the extended instruction translation. -/
theorem instruction_flag_projection {f g : ssa.SsaFunction} {a b : CoreToFullSsa.Link}
    (rows : FunctionRows SameOperands f g) (links : SameLink a b)
    (names : CoreToFullSsa.ExtCtx) (base : Nat) (entry : List ssa.ValId) {before after : ssa.SsaInstr}
    (same : SameOperands before after) :
    instr names f base entry before a = instr names g base entry after b := by
  have clearInstr (fn : ssa.SsaFunction) (link : CoreToFullSsa.Link) (i : ssa.SsaInstr) :
      instr names fn base entry i link = instr names fn base entry (clear i) link := by
    cases i <;> rfl
  rw [clearInstr f a before, clearInstr g b after, show clear before = clear after from same]
  generalize clear after = i
  have target := target_projection rows base
  have types := congrArg ssa.SsaFunction.val_types rows.1
  change g.val_types = f.val_types at types
  have boxSame : ∀ d p, boxResult f d p = boxResult g d p := fun d p =>
    boxResult_of_boxedFor (by unfold CoreToFullSsa.boxedFor; rw [types]) p
  have standard (i : ssa.SsaInstr) := instruction_projection rows links base entry
    (show SameOperands i i from rfl)
  unfold instr
  cases caught : CoreToFullSsa.callEdge i with
  | some site =>
    obtain ⟨ordinary, edge⟩ := site
    dsimp only
    have sameBif : CoreToFullSsa.bifFailure f base entry ordinary edge =
        CoreToFullSsa.bifFailure g base entry ordinary edge := by
      unfold CoreToFullSsa.bifFailure
      rw [same_continuation rows base]
    rw [standard ordinary, target, sameBif]
  | none =>
    rw [standard i]
    cases lowered : CoreToFullSsa.instr g base entry i b with
    | some row =>
      cases row <;> simp only [primitive_block_projection rows]
    | none =>
      cases i
      case RecvWait duration timedOut =>
        cases duration <;> cases timedOut <;> first
          | rfl
          | simp only [types, same_edges rows, same_continuation rows, primitive_block_projection rows,
              CoreToFullSsa.boolRep]
      all_goals simp only [types, same_edges rows, same_continuation rows, primitive_block_projection rows,
        CoreToFullSsa.boolRep, nifArgs_flag_projection rows, boxSame]

theorem terminator_flag_projection {f g : ssa.SsaFunction} {a b : CoreToFullSsa.Link}
    (rows : FunctionRows SameOperands f g) (links : SameLink a b)
    (base : Nat) (entry : List ssa.ValId) (control : ssa.SsaTerm) :
    termBlock f base entry control a = termBlock g base entry control b := by
  cases control <;> simp only [termBlock, term, same_edges rows, terminator_projection rows links]

end BeamcProofs.Sim.BeamToSsa.LiftSsaExt
