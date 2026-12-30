import BeamcProofs.Opt.Extracted.SpecretLayout
import BeamcProofs.Opt.Extracted.EscapeApply

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result BeamcCore.Opt

def clear : ssa.SsaInstr → ssa.SsaInstr
  | .MakeTuple dst elems _ => .MakeTuple dst elems false
  | .Send dst pid msg _ => .Send dst pid msg false
  | instr => instr

def marked : ssa.SsaInstr → Bool
  | .MakeTuple _ _ flag | .Send _ _ _ flag => flag
  | _ => false

def SameOperands (before after : ssa.SsaInstr) : Prop :=
  clear before = clear after

def Clears (before after : ssa.SsaInstr) : Prop :=
  SameOperands before after ∧ (marked after = true → marked before = true)

theorem clear_operands (i : ssa.SsaInstr) : SameOperands i (clear i) := by
  cases i <;> rfl

theorem clear_drops_flag (i : ssa.SsaInstr) : marked (clear i) = false := by
  cases i <;> rfl

theorem clear_monotone (i : ssa.SsaInstr) : Clears i (clear i) :=
  ⟨clear_operands i, fun flag => by rw [clear_drops_flag] at flag; cases flag⟩

theorem clear_fixed (i : ssa.SsaInstr) (empty : marked i = false) : clear i = i := by
  cases i <;> try rfl
  case MakeTuple dst elems flag => cases empty; rfl
  case Send dst pid msg flag => cases empty; rfl

theorem Clears.trans {a b c : ssa.SsaInstr} (ab : Clears a b) (bc : Clears b c) : Clears a c :=
  ⟨ab.1.trans bc.1, fun flag => ab.2 (bc.2 flag)⟩

def BlockRows (relation : ssa.SsaInstr → ssa.SsaInstr → Prop)
    (before after : ssa.SsaBlock) : Prop :=
  after = { before with instrs := after.instrs } ∧
    List.Forall₂ relation before.instrs.val after.instrs.val

def FunctionRows (relation : ssa.SsaInstr → ssa.SsaInstr → Prop)
    (before after : ssa.SsaFunction) : Prop :=
  after = { before with blocks := after.blocks } ∧
    List.Forall₂ (BlockRows relation) before.blocks.val after.blocks.val

def ProgramRows (relation : ssa.SsaInstr → ssa.SsaInstr → Prop)
    (before after : ssa.SsaProgram) : Prop :=
  after = { before with functions := after.functions } ∧
    List.Forall₂ (FunctionRows relation) before.functions.val after.functions.val

theorem all_self {α : Type} {r : α → α → Prop} (self : ∀ x, r x x) (rows : List α) :
    List.Forall₂ r rows rows := by
  induction rows with
  | nil => exact .nil
  | cons hd tl ih => exact .cons (self hd) ih

theorem all_trans {α : Type} {r : α → α → Prop}
    (transitive : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    {a b c : List α} (ab : List.Forall₂ r a b) (bc : List.Forall₂ r b c) : List.Forall₂ r a c := by
  induction ab generalizing c with
  | nil => cases bc; exact .nil
  | cons first _ ih =>
    cases bc with
    | cons second rest => exact .cons (transitive first second) (ih rest)

theorem BlockRows.refl {r : ssa.SsaInstr → ssa.SsaInstr → Prop}
    (self : ∀ i, r i i) (b : ssa.SsaBlock) : BlockRows r b b :=
  ⟨rfl, all_self self _⟩

theorem FunctionRows.refl {r : ssa.SsaInstr → ssa.SsaInstr → Prop}
    (self : ∀ i, r i i) (f : ssa.SsaFunction) : FunctionRows r f f :=
  ⟨rfl, all_self (BlockRows.refl self) _⟩

theorem BlockRows.trans {r : ssa.SsaInstr → ssa.SsaInstr → Prop}
    (transitive : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    {a b c : ssa.SsaBlock} (ab : BlockRows r a b) (bc : BlockRows r b c) : BlockRows r a c :=
  ⟨bc.1.trans (congrArg (fun row : ssa.SsaBlock => { row with instrs := c.instrs }) ab.1),
    all_trans transitive ab.2 bc.2⟩

theorem FunctionRows.trans {r : ssa.SsaInstr → ssa.SsaInstr → Prop}
    (transitive : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    {a b c : ssa.SsaFunction} (ab : FunctionRows r a b) (bc : FunctionRows r b c) : FunctionRows r a c :=
  ⟨bc.1.trans (congrArg (fun f : ssa.SsaFunction => { f with blocks := c.blocks }) ab.1),
    all_trans (r := BlockRows r) (fun ⦃a b c⦄ ab bc => BlockRows.trans transitive (a := a) (b := b) (c := c) ab bc) ab.2 bc.2⟩

theorem FunctionRows.weaken {r s : ssa.SsaInstr → ssa.SsaInstr → Prop} {before after : ssa.SsaFunction}
    (rows : FunctionRows r before after) (implies : ∀ a b, r a b → s a b) : FunctionRows s before after :=
  ⟨rows.1, rows.2.imp (fun _ _ same => ⟨same.1, same.2.imp implies⟩)⟩

theorem edit_list {α : Type} {r : α → α → Prop} (self : ∀ x, r x x)
    {rows : List α} {i : Nat} {old new : α} (atRow : rows[i]? = some old) (edit : r old new) :
    List.Forall₂ r rows (rows.set i new) := by
  induction rows generalizing i with
  | nil => simp at atRow
  | cons hd tl ih =>
    cases i with
    | zero =>
      have same : hd = old := by simpa using atRow
      exact .cons (same.symm ▸ edit) (all_self self _)
    | succ pos =>
      exact .cons (self hd) (ih (by simpa using atRow))

theorem replace_instruction {r : ssa.SsaInstr → ssa.SsaInstr → Prop} (self : ∀ i, r i i)
    {rows : Specret.Blocks} {b i : Usize} {row : ssa.SsaBlock} {before after : ssa.SsaInstr}
    (atBlock : rows.val[b.val]? = some row) (atInstr : row.instrs.val[i.val]? = some before)
    (edit : r before after) :
    List.Forall₂ (BlockRows r) rows.val
      (rows.set b { row with instrs := row.instrs.set i after }).val := by
  rw [alloc.vec.Vec.set_val_eq]
  refine edit_list (BlockRows.refl self) atBlock ⟨rfl, ?_⟩
  rw [alloc.vec.Vec.set_val_eq]
  exact edit_list self atInstr edit

end BeamcProofs.Opt.Extracted.EscapeFlags
