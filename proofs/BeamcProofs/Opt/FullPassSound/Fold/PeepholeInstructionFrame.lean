import BeamcProofs.Opt.FullPassSound.Fold.PeepholeOperand

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)

/-- These source opcodes contain the branches that can emit no instruction. -/
def PeepholeErasedOpcode : ssa.SsaInstr → Prop
  | .BoxI64 .. | .UnboxI64 .. | .TupleGet .. | .ConsHead .. | .ConsTail .. => True
  | .Prim _ .FloatBox _ _ | .Prim _ .FloatUnbox _ _ | .Prim _ .FloatFromTerm _ _ => True
  | _ => False

private theorem erased_opcode_substitution {original rewritten : ssa.SsaInstr} {aliases : Slice ssa.ValId}
    (substituted : opt.ir.instr_subst_uses original aliases = ok rewritten) :
    PeepholeErasedOpcode rewritten → PeepholeErasedOpcode original := by
  cases original <;>
    simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at substituted
  case' RecvWait timeout destination =>
    cases timeout <;> simp only [bind_eq_ok] at substituted
  all_goals
    repeat' first
      | obtain ⟨_, _, substituted⟩ := substituted
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at substituted
        rw [bind_eq_ok] at substituted
    cases Result.ok_injective substituted
    try exact id
  case Prim => cases ‹ssa.PrimOp› <;> cases ‹Option ssa.BlockId› <;> exact id

/-- Allocation extends each occupied value-fact row. In particular, the
scan never rewrites a fact for an existing slot. -/
def PeepholeFactRowsExtend (before after : opt.facts.Facts) : Prop :=
  ∀ {function : Nat} {row : alloc.vec.Vec witness.ValFact},
    before.vals.val[function]? = some row →
    ∃ updated, after.vals.val[function]? = some updated ∧ row.val <+: updated.val

theorem PeepholeFactRowsExtend.refl (facts : opt.facts.Facts) :
    PeepholeFactRowsExtend facts facts :=
  fun found => ⟨_, found, List.prefix_refl _⟩

theorem PeepholeFactRowsExtend.trans {a b c : opt.facts.Facts}
    (first : PeepholeFactRowsExtend a b) (second : PeepholeFactRowsExtend b c) :
    PeepholeFactRowsExtend a c := by
  intro index row found
  obtain ⟨middle, present, prior⟩ := first found
  obtain ⟨new, latest, later⟩ := second present
  exact ⟨new, latest, prior.trans later⟩

private theorem new_value_fact_rows {f g : ssa.SsaFunction} {facts learned : opt.facts.Facts}
    {fi : Usize} {ty : ssa.ValType} {fact : witness.ValFact} {dst : ssa.ValId}
    (ran : opt.rewrite.new_val f facts fi ty fact = ok (dst, g, learned)) :
    PeepholeFactRowsExtend facts learned := by
  obtain ⟨_, _, _, row, updated, located, appended, rfl⟩ := new_value_shape ran
  intro function old found
  change ∃ new, (facts.vals.set fi updated).val[function]? = some new ∧ old.val <+: new.val
  rw [alloc.vec.Vec.set_val_eq]
  by_cases selected : function = fi.val
  · subst function
    cases Option.some.inj (found.symm.trans located)
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp located).1]
    exact ⟨updated, rfl, ⟨[fact], appended.symm⟩⟩
  · rw [List.getElem?_set_ne (Ne.symm selected)]
    exact ⟨old, found, List.prefix_refl _⟩

/-- Each occupied fact row has one entry per typed value slot. -/
def PeepholeFactRowMatches (f : ssa.SsaFunction) (facts : opt.facts.Facts) (fi : Usize) : Prop :=
  ∃ row, facts.vals.val[fi.val]? = some row ∧ row.val.length = f.val_types.val.length

theorem new_value_keeps_fact_row {f g : ssa.SsaFunction} {facts learned : opt.facts.Facts}
    {fi : Usize} {ty : ssa.ValType} {fact : witness.ValFact} {dst : ssa.ValId}
    (run : opt.rewrite.new_val f facts fi ty fact = ok (dst, g, learned))
    (matched : PeepholeFactRowMatches f facts fi) : PeepholeFactRowMatches g learned fi := by
  obtain ⟨row, atRow, width⟩ := matched
  obtain ⟨_, types, _, old, updated, located, appended, rfl⟩ := new_value_shape run
  cases Option.some.inj (located.symm.trans atRow)
  refine ⟨updated, ?_, ?_⟩
  · change (facts.vals.set fi updated).val[fi.val]? = some updated
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp atRow).1]
  · rw [appended, types, List.length_append, List.length_append, width]
    rfl

structure PeepholeInstructionFrame (fi : Usize) (before after : ssa.SsaFunction)
    (initial final : opt.facts.Facts) (leading code : alloc.vec.Vec ssa.SsaInstr) : Prop where
  fields : { after with val_types := before.val_types } = before
  types : before.val_types.val <+: after.val_types.val
  instructions : leading.val <+: code.val
  valueFacts : PeepholeFactRowsExtend initial final
  matchedWidth : PeepholeFactRowMatches before initial fi → PeepholeFactRowMatches after final fi

theorem PeepholeInstructionFrame.refl {fi : Usize} (f : ssa.SsaFunction) (facts : opt.facts.Facts) (code : alloc.vec.Vec ssa.SsaInstr) :
    PeepholeInstructionFrame fi f f facts facts code code :=
  ⟨rfl, List.prefix_refl _, List.prefix_refl _, PeepholeFactRowsExtend.refl facts, id⟩

theorem PeepholeInstructionFrame.trans {fi : Usize} {f g h : ssa.SsaFunction}
    {facts learned final : opt.facts.Facts} {old middle new : alloc.vec.Vec ssa.SsaInstr}
    (first : PeepholeInstructionFrame fi f g facts learned old middle)
    (second : PeepholeInstructionFrame fi g h learned final middle new) :
    PeepholeInstructionFrame fi f h facts final old new := by
  refine ⟨?_, first.types.trans second.types, first.instructions.trans second.instructions, PeepholeFactRowsExtend.trans first.valueFacts second.valueFacts,
    fun matched => second.matchedWidth (first.matchedWidth matched)⟩
  have same := congrArg (fun (fn : ssa.SsaFunction) => { fn with val_types := f.val_types })
    second.fields
  exact same.trans first.fields

private theorem peephole_operand_frame {f g : ssa.SsaFunction} {facts learned : opt.facts.Facts}
    {fi : Usize} {origins recorded : alloc.vec.Vec opt.fold.Origin}
    {before after : alloc.vec.Vec ssa.SsaInstr} {src : ssa.ValId} {raw : Option ssa.ValId}
    (ran : opt.fold.int_operand f facts fi origins before src = ok (raw, g, learned, recorded, after)) :
    PeepholeInstructionFrame fi f g facts learned before after := by
  cases peephole_integer_operand ran with
  | boxed => exact .refl _ _ _
  | unavailable => exact .refl _ _ _
  | constant _ allocated pushed _ =>
    obtain ⟨_, types, fields, _⟩ := new_value_shape allocated
    exact ⟨fields, ⟨_, types.symm⟩, ⟨_, pushed.symm⟩, new_value_fact_rows allocated, new_value_keeps_fact_row allocated⟩

private theorem peephole_alloc_frame {f g : ssa.SsaFunction} {facts learned : opt.facts.Facts}
    {fi : Usize} {ty : ssa.ValType} {fact : witness.ValFact} {dst : ssa.ValId}
    (code : alloc.vec.Vec ssa.SsaInstr)
    (ran : opt.rewrite.new_val f facts fi ty fact = ok (dst, g, learned)) :
    PeepholeInstructionFrame fi f g facts learned code code := by
  obtain ⟨_, types, fields, _⟩ := new_value_shape ran
  exact ⟨fields, ⟨_, types.symm⟩, List.prefix_refl _, new_value_fact_rows ran, new_value_keeps_fact_row ran⟩

private theorem peephole_push_frame {fi : Usize} {f : ssa.SsaFunction} {facts : opt.facts.Facts} {ins : ssa.SsaInstr}
    {before after : alloc.vec.Vec ssa.SsaInstr} (pushed : alloc.vec.Vec.push before ins = ok after) :
    PeepholeInstructionFrame fi f f facts facts before after :=
  ⟨rfl, List.prefix_refl _, ⟨_, (push_ok _ _ _ pushed).symm⟩, PeepholeFactRowsExtend.refl facts, id⟩

private theorem choose_arithmetic_keeps_function {f : ssa.SsaFunction}
    {facts : opt.facts.Facts} {op : U8} {temporary left right : ssa.ValId}
    {result : ssa.SsaFunction × opt.facts.Facts × ssa.SsaInstr}
    (ran : (if op = 0#u8 then ok (f, facts, ssa.SsaInstr.Add temporary left right none)
      else do
        let opcode ← if op = 1#u8 then ok (ssa.SsaInstr.Sub temporary left right none)
          else ok (ssa.SsaInstr.Mul temporary left right none)
        ok (f, facts, opcode)) = ok result) :
    result.1 = f ∧ result.2.1 = facts := by
  split at ran
  · cases Result.ok_injective ran
    exact ⟨rfl, rfl⟩
  · change Std.bind _ _ = _ at ran
    rw [bind_eq_ok] at ran
    obtain ⟨_, _, chosen⟩ := ran
    cases Result.ok_injective chosen
    exact ⟨rfl, rfl⟩

attribute [local irreducible] Result.ok

open Lean Meta Elab Tactic in
local elab "expose_peephole_ok " equation:ident : tactic => withMainContext do
  let proof ← getFVarId equation
  let type ← proof.getType
  let some lhs := type.getAppArgs[1]? | throwError "Expected a result equation"
  let reduced ← whnf lhs
  unless reduced.getAppFn.isConstOf ``Result.ok do throwError "Expected a successful result"
  unless lhs == reduced do
    let unfolded ← mkEq reduced type.getAppArgs[2]!
    replaceMainGoal [← (← getMainGoal).replaceLocalDeclDefEq proof unfolded]

set_option maxHeartbeats 3000000 in
/-- Only a slot allocation changes the selected function during one call
of the production peephole instruction rewriter. Its output always extends
the instructions already emitted for the row. -/
private theorem peephole_instruction_emission {f g : ssa.SsaFunction} {facts learned : opt.facts.Facts}
    {fi : Usize} {lit : Slice ssa.LitNode} {ins : ssa.SsaInstr}
    {origins recorded : opt.fold.PeepholeState} {before after : alloc.vec.Vec ssa.SsaInstr}
    (ran : opt.fold.peephole_instr f facts fi lit ins origins before = ok (g, learned, recorded, after)) :
    PeepholeInstructionFrame fi f g facts learned before after ∧
      (before.val.length < after.val.length ∨ PeepholeErasedOpcode ins) := by
  unfold opt.fold.peephole_instr at ran
  rw [bind_eq_ok] at ran
  obtain ⟨rewritten, substituted, ran⟩ := ran
  rw [bind_eq_ok] at ran
  obtain ⟨⟨middle, midFacts, opcode, midCode, aliases, midOrigins, keep⟩, prepared, ran⟩ := ran
  have frame : PeepholeInstructionFrame fi f middle facts midFacts before midCode := by
    clear ran substituted
    cases rewritten
    case' Prim _ op _ exit =>
      cases op
      case' Cmp comparison => cases comparison <;> cases exit
      case' FloatBox => cases exit
    all_goals
      repeat' first
        | dsimp only at prepared
        | (cases Result.ok_injective prepared; exact .refl _ _ _)
        | (cases Result.ok_injective prepared
           solve_by_elim [PeepholeInstructionFrame.trans])
        | (have same := Result.ok_injective prepared
           have sameFn : _ = middle := congrArg Prod.fst same
           have sameFacts : _ = midFacts := congrArg (fun tuple => tuple.2.1) same
           have sameCode : _ = midCode := congrArg (fun tuple => tuple.2.2.2.1) same
           rw [← sameFn, ← sameFacts, ← sameCode]
           solve_by_elim [PeepholeInstructionFrame.refl, PeepholeInstructionFrame.trans])
        | rw [arithmeticPreserved.1, arithmeticPreserved.2] at prepared
        | (change Std.bind _ _ = _ at prepared
           rw [bind_eq_ok] at prepared
           obtain ⟨value, step, prepared⟩ := prepared
           first
           | (cases Result.ok_injective step; clear step)
           | rcases value with ⟨raw, nextFn, nextFacts, nextOrigin, nextCode⟩
             have conversion := peephole_operand_frame step
             cases raw
           | rcases value with ⟨temp, nextFn, nextFacts⟩
             have allocation code := peephole_alloc_frame code step
           | have pushed fn facts := peephole_push_frame (fi := fi) (f := fn) (facts := facts) step
           | (have fields : ssa.SsaFunction × opt.facts.Facts × ssa.ValId × ssa.ValId × ssa.ValId ×
                alloc.vec.Vec ssa.SsaInstr × alloc.vec.Vec opt.fold.Origin := value
              clear fields
              rcases value with ⟨fn, fx, dst, lhs, rhs, code, origins'⟩
              have mapped := Result.ok_injective prepared
              clear prepared
              cases mapped
              have prepared := step
              clear step)
           | (have fields : ssa.SsaFunction × opt.facts.Facts × ssa.SsaInstr ×
                alloc.vec.Vec ssa.SsaInstr × alloc.vec.Vec opt.fold.Origin := value
              clear fields
              rcases value with ⟨fn, fx, instruction, code, origins'⟩
              have mapped := Result.ok_injective prepared
              clear prepared
              cases mapped
              have prepared := step
              clear step)
           | (have fields : ssa.SsaFunction × opt.facts.Facts × alloc.vec.Vec ssa.ValId ×
                ssa.FloatOp × alloc.vec.Vec ssa.ValId × Option ssa.BlockId ×
                alloc.vec.Vec ssa.SsaInstr × alloc.vec.Vec opt.fold.Origin := value
              clear fields
              rcases value with ⟨fn, fx, dsts, fo, args, failExit, code, origins'⟩
              have mapped := Result.ok_injective prepared
              clear prepared
              cases mapped
              have prepared := step
              clear step)
           | (have fields : ssa.SsaFunction × opt.facts.Facts × alloc.vec.Vec ssa.ValId ×
                ssa.FloatOp × alloc.vec.Vec ssa.ValId ×
                alloc.vec.Vec ssa.SsaInstr × alloc.vec.Vec opt.fold.Origin := value
              clear fields
              rcases value with ⟨fn, fx, dsts, fo, args, code, origins'⟩
              have mapped := Result.ok_injective prepared
              clear prepared
              cases mapped
              have prepared := step
              clear step)
           | have arithmeticPreserved := choose_arithmetic_keeps_function step
           | clear step)
        | split at prepared
    all_goals
      have same := Result.ok_injective prepared
      have sameFn : _ = middle := congrArg Prod.fst same
      have sameFacts : _ = midFacts := congrArg (fun tuple => tuple.2.1) same
      have sameCode : _ = midCode := congrArg (fun tuple => tuple.2.2.2.1) same
      rw [← sameFn, ← sameFacts, ← sameCode]
      apply PeepholeInstructionFrame.trans (second := pushed _ _)
      apply PeepholeInstructionFrame.trans (second := allocation _)
      exact PeepholeInstructionFrame.trans (by assumption) conversion
  cases keep
  · cases Result.ok_injective ran
    refine ⟨frame, .inr (erased_opcode_substitution substituted ?_)⟩
    clear frame substituted
    cases rewritten
    case' Prim _ op _ exit =>
      cases op
      case' Cmp comparison => cases comparison <;> cases exit
    all_goals
      first
      | exact True.intro
      | exfalso
    all_goals
      repeat' first
        | dsimp only at prepared
        | (expose_peephole_ok prepared
           have impossible : true = false := congrArg
             (fun result : ssa.SsaFunction × opt.facts.Facts × ssa.SsaInstr × alloc.vec.Vec ssa.SsaInstr ×
                alloc.vec.Vec ssa.ValId × alloc.vec.Vec opt.fold.Origin × Bool => result.2.2.2.2.2.2)
             (Result.ok_injective prepared)
           cases impossible)
        | (change Std.bind _ _ = _ at prepared
           rw [bind_eq_ok] at prepared
           obtain ⟨value, _, prepared⟩ := prepared
           try rcases value with ⟨a, b, c, d, e⟩)
  · change Std.bind (alloc.vec.Vec.push midCode opcode) (fun output =>
      ok (middle, midFacts, (⟨aliases, midOrigins⟩ : opt.fold.PeepholeState), output)) = _ at ran
    rw [bind_eq_ok] at ran
    obtain ⟨output, pushed, ran⟩ := ran
    cases Result.ok_injective ran
    refine ⟨frame.trans (peephole_push_frame pushed), .inl ?_⟩
    rw [push_ok _ _ _ pushed, List.length_append, List.length_singleton]
    exact Nat.lt_succ_of_le frame.instructions.length_le

theorem peephole_instruction_frame {f g : ssa.SsaFunction} {facts learned : opt.facts.Facts}
    {fi : Usize} {lit : Slice ssa.LitNode} {ins : ssa.SsaInstr}
    {origins recorded : opt.fold.PeepholeState} {before after : alloc.vec.Vec ssa.SsaInstr}
    (ran : opt.fold.peephole_instr f facts fi lit ins origins before = ok (g, learned, recorded, after)) :
    PeepholeInstructionFrame fi f g facts learned before after :=
  (peephole_instruction_emission ran).1

theorem peephole_instruction_erased {f g : ssa.SsaFunction} {facts learned : opt.facts.Facts}
    {fi : Usize} {lit : Slice ssa.LitNode} {ins : ssa.SsaInstr}
    {origins recorded : opt.fold.PeepholeState} {before after : alloc.vec.Vec ssa.SsaInstr}
    (ran : opt.fold.peephole_instr f facts fi lit ins origins before = ok (g, learned, recorded, after))
    (empty : after.val = before.val) : PeepholeErasedOpcode ins := by
  rcases (peephole_instruction_emission ran).2 with grew | erasable
  · rw [empty] at grew
    exact (Nat.lt_irrefl _ grew).elim
  · exact erasable

end BeamcProofs.Opt.FullPassSound.Fold
