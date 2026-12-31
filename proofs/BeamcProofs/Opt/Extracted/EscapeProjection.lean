import BeamcProofs.Opt.Extracted.EscapeFlags
import BeamcProofs.Opt.Extracted.CoreToFullSsa

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas.Std BeamcCore.Opt Lean
open Spec FullMachine FullSsa

-- Refer to the existing bridge helpers while the bridge module is frozen.
local macro "bridge " field:ident : term =>
  pure (mkIdent (mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (`BeamcProofs.Opt.Extracted.CoreToFullSsa ++ field.getId)))

local macro "unfold_bridge " field:ident : tactic =>
  let actual := mkIdent (mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (`BeamcProofs.Opt.Extracted.CoreToFullSsa ++ field.getId))
  `(tactic| unfold $actual:ident)

local macro "bridge_simp " field:ident : command =>
  let actual := mkIdent (mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (`BeamcProofs.Opt.Extracted.CoreToFullSsa ++ field.getId))
  `(command| attribute [local simp] $actual:ident)

bridge_simp smallValue
bridge_simp arith
bridge_simp divide
bridge_simp isI64

theorem FunctionRows.pc {r : ssa.SsaInstr → ssa.SsaInstr → Prop} {f g : ssa.SsaFunction}
    (rows : FunctionRows r f g) (base index : Nat) :
    CoreToFullSsa.blockPc f base index = CoreToFullSsa.blockPc g base index := by
  unfold CoreToFullSsa.blockPc
  have aligned := rows.2
  generalize f.blocks.val = left at aligned ⊢
  generalize g.blocks.val = right at aligned ⊢
  induction aligned generalizing index base with
  | nil => rfl
  | cons row _ ih =>
    cases index with
    | zero => rfl
    | succ n =>
      simp only [List.take_succ_cons, List.foldl_cons, row.2.length_eq]
      exact ih _ _

theorem FunctionRows.block_pair {r : ssa.SsaInstr → ssa.SsaInstr → Prop} {f g : ssa.SsaFunction}
    (rows : FunctionRows r f g) (i : Nat) :
    match f.blocks.val[i]?, g.blocks.val[i]? with
    | none, none => True
    | some b, some c => BlockRows r b c
    | _, _ => False := by
  have related := rows.2
  generalize f.blocks.val = left at related ⊢
  generalize g.blocks.val = right at related ⊢
  induction related generalizing i with
  | nil => trivial
  | cons first _ ih => cases i with
    | zero => exact first
    | succ k => exact ih k

private theorem same_value_type {f g : ssa.SsaFunction} (rows : FunctionRows SameOperands f g) :
    (bridge valueType) f = (bridge valueType) g := by
  unfold FunctionRows at rows
  have types := congrArg ssa.SsaFunction.val_types rows.1
  funext v
  change f.val_types.val[v.val]? = g.val_types.val[v.val]?
  rw [types]

theorem same_continuation {f g : ssa.SsaFunction} (rows : FunctionRows SameOperands f g) (base : Nat) :
    (bridge continuation) f base = (bridge continuation) g base := by
  funext destination
  cases destination with
  | none => rfl
  | some dest =>
    have rel := rows.block_pair dest.val
    cases source : f.blocks.val[dest.val]? <;> cases target : g.blocks.val[dest.val]? <;>
      simp only [source, target] at rel
    case none.none => unfold_bridge continuation; simp [source, target]
    case some.some b c =>
      have params := congrArg ssa.SsaBlock.params rel.1
      unfold_bridge continuation
      simp [source, target, params, rows.pc]

theorem same_edges {f g : ssa.SsaFunction} (rows : FunctionRows SameOperands f g)
    (base : Nat) (entry : List ssa.ValId) (dest : ssa.BlockId) (args : List ssa.ValId) :
    CoreToFullSsa.edge f base entry dest args = CoreToFullSsa.edge g base entry dest args := by
  have rel := rows.block_pair dest.val
  cases source : f.blocks.val[dest.val]? <;> cases target : g.blocks.val[dest.val]? <;>
    simp only [source, target] at rel
  case none.none => simp [CoreToFullSsa.edge, source, target]
  case some.some b c =>
    have params := congrArg ssa.SsaBlock.params rel.1
    simp [CoreToFullSsa.edge, source, target, params, rows.pc]

structure SameLink (a b : CoreToFullSsa.Link) : Prop where
  exports : a.exportId = b.exportId
  closures : a.funs = b.funs
  literals : a.literal = b.literal
  callees : ∀ id,
    match a.callee id, b.callee id with
    | none, none => True
    | some (f, x), some (g, y) => FunctionRows SameOperands f g ∧ x = y
    | _, _ => False
  funIndex : a.funIndex = b.funIndex

private theorem same_direct_calls {a b : CoreToFullSsa.Link} (links : SameLink a b)
    (caller : Nat) (entry : List ssa.ValId) (id : ssa.FuncId) (args : List ssa.ValId) (mode : CallMode) :
    (bridge directCall) caller entry a id args mode = (bridge directCall) caller entry b id args mode := by
  have rel := links.callees id
  cases source : a.callee id <;> cases target : b.callee id <;> simp only [source, target] at rel
  case none.none => unfold_bridge directCall; simp [source, target]
  case some.some old new =>
    obtain ⟨f, x⟩ := old
    obtain ⟨g, y⟩ := new
    obtain ⟨rows, rfl⟩ := rel
    unfold_bridge directCall
    have params := congrArg ssa.SsaFunction.param_types rows.1
    change g.param_types = f.param_types at params
    have results := congrArg ssa.SsaFunction.ret_types rows.1
    change g.ret_types = f.ret_types at results
    have convention := congrArg ssa.SsaFunction.conv rows.1
    change g.conv = f.conv at convention
    have moduleId := congrArg ssa.SsaFunction.mod_atom rows.1
    change g.mod_atom = f.mod_atom at moduleId
    have functionId := congrArg ssa.SsaFunction.fun_atom rows.1
    change g.fun_atom = f.fun_atom at functionId
    rw [source, target]
    change Option.bind (some (f, x)) _ = Option.bind (some (g, x)) _
    simp only [Option.bind_some, params, results, convention, moduleId, functionId, links.exports]

private theorem same_closure_creation {f g : ssa.SsaFunction} {a b : CoreToFullSsa.Link}
    (links : SameLink a b) (base : Nat) (entry : List ssa.ValId) (dst : ssa.ValId)
    (id : ssa.FuncId) (free : Specret.Values) :
    CoreToFullSsa.instr f base entry (.MakeFun dst id free) a =
      CoreToFullSsa.instr g base entry (.MakeFun dst id free) b := by
  have rel := links.callees id
  cases source : a.callee id <;> cases target : b.callee id <;> simp only [source, target] at rel
  case none.none => simp [CoreToFullSsa.instr, source, target]
  case some.some old new =>
    obtain ⟨callee, x⟩ := old
    obtain ⟨revised, y⟩ := new
    obtain ⟨rows, rfl⟩ := rel
    have modId := congrArg ssa.SsaFunction.mod_atom rows.1
    change revised.mod_atom = callee.mod_atom at modId
    simp [CoreToFullSsa.instr, CoreToFullSsa.Link.closureKey, source, target, modId, links.closures, links.funIndex]

theorem instruction_projection {f g : ssa.SsaFunction} {a b : CoreToFullSsa.Link}
    (rows : FunctionRows SameOperands f g) (links : SameLink a b) (base : Nat)
    (entry : List ssa.ValId) {before after : ssa.SsaInstr} (same : SameOperands before after) :
    CoreToFullSsa.instr f base entry before a = CoreToFullSsa.instr g base entry after b := by
  have types := same_value_type rows
  have exits := same_continuation rows base
  have moduleId := congrArg ssa.SsaFunction.mod_atom rows.1
  change g.mod_atom = f.mod_atom at moduleId
  have vtypes := congrArg ssa.SsaFunction.val_types rows.1
  have onClear (s : ssa.SsaFunction) (link : CoreToFullSsa.Link) (i : ssa.SsaInstr) :
      CoreToFullSsa.instr s base entry i link = CoreToFullSsa.instr s base entry (clear i) link := by
    cases i <;> rfl
  change clear before = clear after at same
  calc
    _ = CoreToFullSsa.instr f base entry (clear before) a := onClear f a before
    _ = CoreToFullSsa.instr f base entry (clear after) a := by rw [same]
    _ = CoreToFullSsa.instr g base entry (clear after) b := ?_
    _ = _ := (onClear g b after).symm
  generalize clear after = instr
  cases instr
  case MakeFun dst id free => exact same_closure_creation links base entry dst id free
  case CallDirect dsts id args failure =>
    cases failure
    · simp only [CoreToFullSsa.instr, moduleId, same_direct_calls links]
    · rfl
  case CallBif dst modAtom funAtom args failure => cases failure <;> rfl
  case CallApply dst modValue funValue args failure => cases failure <;> rfl
  case CallFun dst funId args failure => cases failure <;> rfl
  all_goals first
    | rfl
    | solve | simp [CoreToFullSsa.instr, types, exits, links.literals]
    | simp [CoreToFullSsa.instr, types, exits, CoreToFullSsa.boxedFor, vtypes]
    | simp [CoreToFullSsa.instr, types, exits]
      rfl

theorem terminator_projection {f g : ssa.SsaFunction} {a b : CoreToFullSsa.Link}
    (rows : FunctionRows SameOperands f g) (links : SameLink a b) (base : Nat)
    (entry : List ssa.ValId) (localEntry : ssa.FuncId → Option Nat) (term : ssa.SsaTerm) :
    CoreToFullSsa.term f base entry localEntry term a = CoreToFullSsa.term g base entry localEntry term b := by
  have moduleId := congrArg ssa.SsaFunction.mod_atom rows.1
  change g.mod_atom = f.mod_atom at moduleId
  cases term
  case TailCallDirect id args =>
    have callee := links.callees id
    cases left : a.callee id <;> cases right : b.callee id <;> simp only [left, right] at callee
    · simp only [CoreToFullSsa.term, left, right]
    · simp [CoreToFullSsa.term, left, right, moduleId, same_direct_calls links]
  all_goals first | rfl | simp only [CoreToFullSsa.term, same_edges rows]

theorem map_option_eq {α β γ : Type} {r : α → β → Prop} {xs : List α} {ys : List β}
    {f : α → Option γ} {g : β → Option γ} (same : List.Forall₂ r xs ys)
    (pointwise : ∀ a b, r a b → f a = g b) : xs.mapM f = ys.mapM g := by
  induction same with
  | nil => rfl
  | cons related _ ih =>
    simp [List.mapM_cons, pointwise _ _ related, ih]

private theorem block_projection {f g : ssa.SsaFunction} {a b : CoreToFullSsa.Link} {old new : ssa.SsaBlock}
    (rows : FunctionRows SameOperands f g) (linked : SameLink a b) (code : BlockRows SameOperands old new)
    (base : Nat) (entry : List ssa.ValId) (localEntry : ssa.FuncId → Option Nat) :
    CoreToFullSsa.block f base entry localEntry old a = CoreToFullSsa.block g base entry localEntry new b := by
  have term := congrArg ssa.SsaBlock.term code.1
  change new.term = old.term at term
  unfold CoreToFullSsa.block
  rw [map_option_eq code.2 (fun _ _ => instruction_projection rows linked base entry),
    term, terminator_projection rows linked]

theorem FunctionRows.entry_params {r : ssa.SsaInstr → ssa.SsaInstr → Prop}
    {f g : ssa.SsaFunction} (rows : FunctionRows r f g) :
    f.blocks.val.head?.map ssa.SsaBlock.params = g.blocks.val.head?.map ssa.SsaBlock.params := by
  have related := rows.2
  generalize f.blocks.val = left at related ⊢
  generalize g.blocks.val = right at related ⊢
  cases related with
  | nil => rfl
  | cons first _ =>
    have params := congrArg ssa.SsaBlock.params first.1
    exact congrArg some params.symm

theorem function_projection {f g : ssa.SsaFunction} {a b : CoreToFullSsa.Link}
    (rows : FunctionRows SameOperands f g) (linked : SameLink a b)
    (base : Nat) (localEntry : ssa.FuncId → Option Nat) :
    CoreToFullSsa.function f base localEntry a = CoreToFullSsa.function g base localEntry b := by
  have head := rows.entry_params
  unfold CoreToFullSsa.function
  cases source : f.blocks.val.head? <;> cases target : g.blocks.val.head? <;> rw [source, target] at head
  case none.some => cases head
  case some.none => cases head
  case none.none => rfl
  case some.some old new =>
    have params := Option.some.inj head
    change (do
      let blocks ← f.blocks.val.mapM (fun row => CoreToFullSsa.block f base old.params.val localEntry row a)
      pure blocks.flatten.toArray) = (do
      let blocks ← g.blocks.val.mapM (fun row => CoreToFullSsa.block g base new.params.val localEntry row b)
      pure blocks.flatten.toArray)
    rw [← params, map_option_eq rows.2 (fun _ _ same =>
      block_projection rows linked same base old.params.val localEntry)]


end BeamcProofs.Opt.Extracted.EscapeFlags
