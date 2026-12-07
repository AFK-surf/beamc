import BeamcProofs.Opt.Extracted.LinkExtend
/-
  Reference lowering succeeds by shape.

  Whether an instruction lowers depends on its function only through the
  value types, the module and the parameter counts of the blocks it can
  leave to; not on the base PC. A function with the same module and block
  parameters, and the same value types up to fresh `Term` values, lowers the
  instructions (`SameShape.instr_some`), terminators and functions the other
  lowers.
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Internal

/-- The parts of a function that decide whether its code lowers. -/
structure SameShape (f g : ssa.SsaFunction) : Prop where
  types : ∀ id : Nat, g.val_types.val[id]? = f.val_types.val[id]? ∨
    (f.val_types.val[id]? = none ∧ g.val_types.val[id]? = some .Term)
  modAtom : g.mod_atom = f.mod_atom
  params : ∀ j : Nat, (g.blocks.val[j]?).map (·.params.val.length) = (f.blocks.val[j]?).map (·.params.val.length)

variable {f g : ssa.SsaFunction}

theorem SameShape.value_some (same : SameShape f g) {id : ssa.ValId} {ty : ssa.ValType}
    (typed : valueType f id = some ty) : valueType g id = some ty := by
  unfold valueType at typed ⊢
  rcases same.types id.val with same' | ⟨none_, _⟩
  · rw [same', typed]
  · rw [none_] at typed; cases typed

theorem SameShape.is_i64 (same : SameShape f g) (id : ssa.ValId) : isI64 g id = isI64 f id := by
  unfold isI64 valueType
  rcases same.types id.val with same' | ⟨none_, term⟩
  · rw [same']
  · rw [none_, term]

theorem SameShape.small_value (same : SameShape f g) {dst : ssa.ValId} {n : Int} {v : FullVal}
    (found : smallValue f dst n = some v) : smallValue g dst n = some v := by
  unfold smallValue at found ⊢
  cases typed : valueType f dst with
  | none => rw [typed] at found; cases found
  | some ty => rw [same.value_some typed]; rw [typed] at found; exact found

theorem SameShape.exit_some (same : SameShape f g) {base base' : Nat} {fail : Option ssa.BlockId}
    {x : Option Nat} (lowered : continuation f base fail = some x) : ∃ y, continuation g base' fail = some y := by
  cases fail with
  | none => exact ⟨none, rfl⟩
  | some target =>
    unfold continuation at lowered ⊢
    have params := same.params target.val
    cases hf : f.blocks.val[target.val]? with
    | none => simp [hf] at lowered
    | some b =>
      rw [hf] at params
      cases hg : g.blocks.val[target.val]? with
      | none => rw [hg] at params; cases params
      | some b' =>
        rw [hg] at params
        have len : b'.params.val.length = b.params.val.length := Option.some.inj params
        simp only [hf, Option.bind_eq_bind, Option.bind_some] at lowered
        simp only [Option.bind_eq_bind]
        split at lowered
        · rename_i empty
          have empty' : b'.params.val = [] := by
            rw [← List.length_eq_zero_iff, len]
            exact List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp empty)
          simp [hg, empty']
        · cases lowered

theorem SameShape.edge_some (same : SameShape f g) {base base' : Nat} {entry : List ssa.ValId}
    {target : ssa.BlockId} {args : List ssa.ValId} {e : Edge} (lowered : edge f base entry target args = some e) :
    ∃ e', edge g base' entry target args = some e' := by
  unfold edge at lowered ⊢
  have params := same.params target.val
  cases hf : f.blocks.val[target.val]? with
  | none => simp [hf] at lowered
  | some b =>
    rw [hf] at params
    cases hg : g.blocks.val[target.val]? with
    | none => rw [hg] at params; cases params
    | some b' =>
      rw [hg] at params
      have len : b'.params.val.length = b.params.val.length := Option.some.inj params
      simp only [hf, Option.bind_eq_bind, Option.bind_some] at lowered
      simp only [Option.bind_eq_bind, Option.bind_some, len]
      split at lowered
      · rename_i fits
        simp [fits]
      · cases lowered

theorem SameShape.divide_some (same : SameShape f g) {base base' : Nat} {entry : List ssa.ValId}
    {remainder : Bool} {dst lhs rhs : ssa.ValId} {fail : ssa.BlockId} {b : Block}
    (lowered : divide f base entry remainder dst lhs rhs fail = some b) :
    ∃ b', divide g base' entry remainder dst lhs rhs fail = some b' := by
  unfold divide at lowered ⊢
  cases h1 : valueType f dst with
  | none => simp [h1] at lowered
  | some t1 =>
    cases h2 : valueType f lhs with
    | none => simp [h1, h2] at lowered
    | some t2 =>
      cases h3 : valueType f rhs with
      | none => simp [h1, h2, h3] at lowered
      | some t3 =>
        rw [same.value_some h1, same.value_some h2, same.value_some h3]
        rw [h1, h2, h3] at lowered
        cases hc : continuation f base (some fail) with
        | none =>
          exfalso
          revert lowered
          simp only [hc]
          split <;> simp
        | some x =>
          obtain ⟨y, hy⟩ := same.exit_some (base' := base') hc
          simp only [hc, hy] at lowered ⊢
          revert lowered
          split <;> simp

/-- **Instructions lower by shape.** -/
theorem SameShape.instr_some (same : SameShape f g) {base base' : Nat} {entry : List ssa.ValId}
    {ins : ssa.SsaInstr} {link : Link} {b : Block} (lowered : instr f base entry ins link = some b) :
    ∃ b', instr g base' entry ins link = some b' := by
  cases ins
  case ConstSmall dst n =>
    simp only [instr, Option.bind_eq_bind] at lowered ⊢
    cases hv : smallValue f dst n.val with
    | none => simp [hv] at lowered
    | some v => simp [same.small_value hv]
  case ConstLiteral dst id =>
    simp only [instr] at lowered ⊢
    cases ht : valueType f dst with
    | none => simp [ht] at lowered
    | some ty => rw [same.value_some ht]; rw [ht] at lowered; exact ⟨b, lowered⟩
  case ConstFloatBits dst bits =>
    simp only [instr] at lowered ⊢
    cases ht : valueType f dst with
    | none => simp [ht] at lowered
    | some ty => rw [same.value_some ht]; rw [ht] at lowered; exact ⟨b, lowered⟩
  case UnboxI64 dst src fail =>
    simp only [instr, Option.bind_eq_bind] at lowered ⊢
    cases hc : continuation f base (some fail) with
    | none => simp [hc] at lowered
    | some x =>
      obtain ⟨y, hy⟩ := same.exit_some (base' := base') hc
      simp [hy]
  case Add dst lhs rhs fail | Sub dst lhs rhs fail | Mul dst lhs rhs fail =>
    simp only [instr] at lowered ⊢
    unfold arith at lowered ⊢
    simp only [Option.bind_eq_bind] at lowered ⊢
    cases hc : continuation f base fail with
    | none => simp [hc] at lowered
    | some x =>
      obtain ⟨y, hy⟩ := same.exit_some (base' := base') hc
      simp [hy]
  case IntDiv dst lhs rhs fail | IntRem dst lhs rhs fail =>
    simp only [instr] at lowered ⊢
    exact same.divide_some lowered
  case CmpEq dst lhs rhs | CmpLt dst lhs rhs =>
    simp only [instr, same.is_i64] at lowered ⊢
    cases ht : valueType f dst with
    | none => simp [ht, intComparison] at lowered
    | some ty => rw [same.value_some ht]; rw [ht] at lowered; exact ⟨b, lowered⟩
  case Prim dsts op args fail =>
    simp only [instr] at lowered ⊢
    split at lowered
    · exact ⟨b, lowered⟩
    · simp only [Option.bind_eq_bind] at lowered ⊢
      cases hp : prim op with
      | none => simp [hp] at lowered
      | some translated =>
        cases hc : continuation f base fail with
        | none => simp [hp, hc] at lowered
        | some x =>
          obtain ⟨y, hy⟩ := same.exit_some (base' := base') hc
          simp [hy]
  case CallDirect dsts id args fail =>
    cases fail with
    | none =>
      simp only [instr, same.modAtom] at lowered ⊢
      exact ⟨b, lowered⟩
    | some _ => simp [instr] at lowered
  case CallBif _ _ _ _ fail => cases fail <;> exact ⟨b, lowered⟩
  case CallApply _ _ _ _ fail => cases fail <;> exact ⟨b, lowered⟩
  case CallFun _ _ _ fail => cases fail <;> exact ⟨b, lowered⟩
  all_goals exact ⟨b, lowered⟩

/-- **Terminators lower by shape.** -/
theorem SameShape.term_some (same : SameShape f g) {base base' : Nat} {entry : List ssa.ValId}
    {t : ssa.SsaTerm} {link : Link} {code : Term} (lowered : term f base entry (fun _ => none) t link = some code) :
    ∃ code', term g base' entry (fun _ => none) t link = some code' := by
  cases t
  case Jump dst args =>
    simp only [term, Option.bind_eq_bind] at lowered ⊢
    cases he : edge f base entry dst args.val with
    | none => simp [he] at lowered
    | some e =>
      obtain ⟨e', he'⟩ := same.edge_some (base' := base') he
      simp [he']
  case Branch cond yes ys no ns =>
    simp only [term, Option.bind_eq_bind] at lowered ⊢
    cases hy : edge f base entry yes ys.val with
    | none => simp [hy] at lowered
    | some e =>
      cases hn : edge f base entry no ns.val with
      | none => simp [hy, hn] at lowered
      | some e₂ =>
        obtain ⟨y', hy'⟩ := same.edge_some (base' := base') hy
        obtain ⟨n', hn'⟩ := same.edge_some (base' := base') hn
        simp [hy', hn']
  case TailCallDirect callee args =>
    simp only [term, same.modAtom] at lowered ⊢
    exact ⟨code, lowered⟩
  all_goals exact ⟨code, lowered⟩

/-- Rows with the same parameters and instructions, and the same terminator
or a return. -/
structure RowsUpToReturns (f g : ssa.SsaFunction) : Prop where
  rows : ∀ (j : Nat) (rg : ssa.SsaBlock), g.blocks.val[j]? = some rg →
    ∃ rf, f.blocks.val[j]? = some rf ∧ rg.params = rf.params ∧ rg.instrs = rf.instrs ∧
      (rg.term = rf.term ∨ ∃ values, rg.term = .Return values)
  entry : ∀ rf, f.blocks.val.head? = some rf → ∃ rg, g.blocks.val.head? = some rg ∧ rg.params = rf.params

/-- **Functions lower by shape.** A function whose rows have the parameters
and instructions of a lowered function, and its terminators or returns,
lowers at any base. -/
theorem SameShape.function_some (same : SameShape f g) (rows : RowsUpToReturns f g) {base base' : Nat}
    {link : Link} {code : Array Block} (lowered : function f base (fun _ => none) link = some code) :
    ∃ code', function g base' (fun _ => none) link = some code' := by
  unfold function at lowered ⊢
  cases hf : f.blocks.val.head? with
  | none => simp [hf] at lowered
  | some ef =>
    obtain ⟨eg, hg, params⟩ := rows.entry ef hf
    simp only [hf, Option.bind_eq_bind, Option.bind_some] at lowered
    simp only [hg, Option.bind_eq_bind, Option.bind_some, params]
    cases hblocks : f.blocks.val.mapM (fun b => block f base ef.params.val (fun _ => none) b link) with
    | none => simp [hblocks] at lowered
    | some blocks =>
      obtain ⟨blocks', run⟩ := mapM_some_of_forall
        (f := fun b => block g base' ef.params.val (fun _ => none) b link)
        (xs := g.blocks.val) (by
          intro rg member
          obtain ⟨j, atJ⟩ := List.getElem?_of_mem member
          obtain ⟨rf, atF, sameParams, sameInstrs, terms⟩ := rows.rows j rg atJ
          obtain ⟨code, built⟩ := mapM_mem_some hblocks (List.mem_of_getElem? atF)
          unfold block at built ⊢
          cases hbody : rf.instrs.val.mapM (fun i => instr f base ef.params.val i link) with
          | none => simp [hbody] at built
          | some body =>
            cases hlast : term f base ef.params.val (fun _ => none) rf.term link with
            | none => simp [hbody, hlast] at built
            | some last =>
              obtain ⟨body', run'⟩ := mapM_some_of_forall (f := fun i => instr g base' ef.params.val i link)
                (xs := rg.instrs.val) (by
                  intro i member
                  rw [sameInstrs] at member
                  obtain ⟨b, hb⟩ := mapM_mem_some hbody member
                  exact same.instr_some hb)
              obtain ⟨last', hlast'⟩ :
                  ∃ last', term g base' ef.params.val (fun _ => none) rg.term link = some last' := by
                rcases terms with same' | ⟨values, isReturn⟩
                · rw [same']
                  exact same.term_some hlast
                · rw [isReturn]
                  exact ⟨_, rfl⟩
              exact ⟨body' ++ [Block.control last'], by simp [run', hlast']⟩)
      simp [run]

end BeamcProofs.Opt.Extracted.CoreToFullSsa
