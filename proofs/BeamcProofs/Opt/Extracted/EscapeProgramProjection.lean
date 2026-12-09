import BeamcProofs.Opt.Extracted.EscapeProjection
import BeamcProofs.Opt.Extracted.ForwardRewrite

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas.Std BeamcCore.Opt Lean
open Spec FullMachine FullSsa

local macro "bridge " field:ident : term =>
  pure (mkIdent (mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (`BeamcProofs.Opt.Extracted.CoreToFullSsa ++ field.getId)))


local macro "unfold_bridge " field:ident : tactic =>
  let actual := mkIdent (mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (`BeamcProofs.Opt.Extracted.CoreToFullSsa ++ field.getId))
  `(tactic| unfold $actual:ident)

def Placed (f g : ssa.SsaFunction × Nat) : Prop :=
  FunctionRows SameOperands f.1 g.1 ∧ f.2 = g.2

private theorem place_functions {left right : List ssa.SsaFunction}
    (rows : List.Forall₂ (FunctionRows SameOperands) left right) (base : Nat) :
    List.Forall₂ Placed ((bridge placeFunctions) left base) ((bridge placeFunctions) right base) := by
  induction rows generalizing base with
  | nil => exact .nil
  | cons same _ ih =>
    unfold_bridge placeFunctions
    exact .cons ⟨same, rfl⟩ (by rw [same.pc, same.2.length_eq]; exact ih _)

private theorem filter_module {left right : List ssa.SsaFunction}
    (rows : List.Forall₂ (FunctionRows SameOperands) left right) (moduleId : Nat) :
    List.Forall₂ (FunctionRows SameOperands)
      (left.filter (fun f => f.mod_atom.val == moduleId))
      (right.filter (fun f => f.mod_atom.val == moduleId)) := by
  induction rows with
  | nil => exact .nil
  | @cons f g _ _ same _ ih =>
    have names := congrArg ssa.SsaFunction.mod_atom same.1
    change g.mod_atom = f.mod_atom at names
    simp only [List.filter_cons, names]
    split
    · exact .cons same ih
    · exact ih

theorem layouts {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q) (m : Nat) :
    List.Forall₂ Placed ((bridge moduleLayout) p m) ((bridge moduleLayout) q m) :=
  place_functions (filter_module rows.2 m) 0

theorem find_entry {left right : List (ssa.SsaFunction × Nat)}
    (rows : List.Forall₂ Placed left right) (id : ssa.FuncId) :
    (bridge findEntry) left id = (bridge findEntry) right id := by
  induction rows with
  | nil => rfl
  | @cons f g _ _ same _ ih =>
    have ids := congrArg ssa.SsaFunction.id same.1.1
    change g.1.id = f.1.id at ids
    unfold_bridge findEntry
    simp only [List.findSome?_cons, ids, same.2]
    split
    · rfl
    · exact ih

private theorem function_pairs {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q) (i : Nat) :
    match p.functions.val[i]?, q.functions.val[i]? with
    | none, none => True
    | some f, some g => FunctionRows SameOperands f g
    | _, _ => False := by
  have related := rows.2
  generalize p.functions.val = left at related ⊢
  generalize q.functions.val = right at related ⊢
  induction related generalizing i with
  | nil => trivial
  | cons first _ ih =>
    cases i with
    | zero => exact first
    | succ i => exact ih i

private theorem captures_agree {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q) :
    (bridge captureCounts) p = (bridge captureCounts) q := by
  let read (instr : ssa.SsaInstr) : Option (Nat × Nat) :=
    match instr with
    | .MakeFun _ id free => some (id.val, free.val.length)
    | _ => none
  have readable {before after : ssa.SsaInstr} (same : SameOperands before after) :
      read before = read after := by
    have invariant (i : ssa.SsaInstr) : read i = read (clear i) := by cases i <;> rfl
    rw [invariant before, invariant after, same]
  have block {b c : ssa.SsaBlock} (same : BlockRows SameOperands b c) :
      b.instrs.val.filterMap read = c.instrs.val.filterMap read := by
    have relation := same.2
    generalize b.instrs.val = left at relation ⊢
    generalize c.instrs.val = right at relation ⊢
    induction relation with
    | nil => rfl
    | cons first _ ih => simp only [List.filterMap_cons, readable first, ih]
  let reads (f : ssa.SsaFunction) := f.blocks.val.flatMap (fun b => b.instrs.val.filterMap read)
  have functions {f g : ssa.SsaFunction} (same : FunctionRows SameOperands f g) : reads f = reads g := by
    unfold reads
    have relation := same.2
    generalize f.blocks.val = left at relation ⊢
    generalize g.blocks.val = right at relation ⊢
    induction relation with
    | nil => rfl
    | cons first _ ih => simp only [List.flatMap_cons, block first, ih]
  change p.functions.val.flatMap reads = q.functions.val.flatMap reads
  have relation := rows.2
  generalize p.functions.val = left at relation ⊢
  generalize q.functions.val = right at relation ⊢
  induction relation with
  | nil => rfl
  | cons first _ ih => simp only [List.flatMap_cons, functions first, ih]

private theorem closure_entries {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q) :
    (bridge closureEntries) p = (bridge closureEntries) q := by
  funext m index
  have rel := function_pairs rows index
  cases left : p.functions.val[index]? <;> cases right : q.functions.val[index]? <;> simp only [left, right] at rel
  case none.none => unfold_bridge closureEntries; simp [left, right]
  case some.some f g =>
    have id := congrArg ssa.SsaFunction.id rel.1
    change g.id = f.id at id
    have modId := congrArg ssa.SsaFunction.mod_atom rel.1
    change g.mod_atom = f.mod_atom at modId
    have params := congrArg ssa.SsaFunction.param_types rel.1
    change g.param_types = f.param_types at params
    have convention := congrArg ssa.SsaFunction.conv rel.1
    change g.conv = f.conv at convention
    unfold_bridge closureEntries
    rw [left, right]
    change Option.bind (some f) _ = Option.bind (some g) _
    simp only [Option.bind_some, captures_agree rows, id, modId, params, convention,
      find_entry (layouts rows m)]

theorem agree_links {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q) :
    SameLink (CoreToFullSsa.programLink p) (CoreToFullSsa.programLink q) := by
  have exports := congrArg ssa.SsaProgram.exports rows.1
  change q.exports = p.exports at exports
  have literals := congrArg ssa.SsaProgram.literals rows.1
  change q.literals = p.literals at literals
  have records := congrArg ssa.SsaProgram.records rows.1
  change q.records = p.records at records
  refine ⟨?_, closure_entries rows, ?_, ?_⟩
  · simp only [CoreToFullSsa.programLink]
    unfold_bridge exportId
    rw [exports]
  · simp only [CoreToFullSsa.programLink, CoreToFullSsa.literalTable_congr literals records]
  · intro id
    have rel := function_pairs rows id.val
    cases left : p.functions.val[id.val]? <;> cases right : q.functions.val[id.val]? <;> simp only [left, right] at rel
    case none.none => simp only [CoreToFullSsa.programLink]; unfold_bridge callee; simp [left, right]
    case some.some f g =>
      have funId := congrArg ssa.SsaFunction.id rel.1
      change g.id = f.id at funId
      have modId := congrArg ssa.SsaFunction.mod_atom rel.1
      change g.mod_atom = f.mod_atom at modId
      simp only [CoreToFullSsa.programLink]
      unfold_bridge callee
      rw [left, right]
      change (match Option.bind (β := ssa.SsaFunction × Nat) (some f) _,
          Option.bind (β := ssa.SsaFunction × Nat) (some g) _ with
        | none, none => True
        | some (source, x), some (target, y) => FunctionRows SameOperands source target ∧ x = y
        | _, _ => False)
      simp only [Option.bind_some, funId, modId]
      rw [find_entry (layouts rows f.mod_atom.val)]
      by_cases different : f.id.val ≠ id.val
      · simp only [ite_eq_left different]
      · simp only [ite_eq_right different]
        generalize (bridge findEntry) ((bridge moduleLayout) q f.mod_atom.val) id = location
        cases location
        · trivial
        · exact ⟨rel, rfl⟩

private theorem module_code {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q) (m : Nat) :
    (bridge moduleCode) p (CoreToFullSsa.programLink p) m =
      (bridge moduleCode) q (CoreToFullSsa.programLink q) m := by
  have funcs : ((bridge moduleLayout) p m).mapM
      (fun (f, base) => CoreToFullSsa.function f base (fun _ => none) (CoreToFullSsa.programLink p)) =
    ((bridge moduleLayout) q m).mapM
      (fun (f, base) => CoreToFullSsa.function f base (fun _ => none) (CoreToFullSsa.programLink q)) := by
    apply map_option_eq (layouts rows m)
    rintro ⟨f, base⟩ ⟨g, base'⟩ ⟨related, rfl⟩
    exact function_projection related (agree_links rows) base _
  unfold_bridge moduleCode
  dsimp only
  rw [funcs]

theorem ProgramRows.module_ids {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q) :
    p.functions.val.map (·.mod_atom.val) = q.functions.val.map (·.mod_atom.val) := by
  have relation := rows.2
  generalize p.functions.val = left at relation ⊢
  generalize q.functions.val = right at relation ⊢
  induction relation with
  | nil => rfl
  | cons first _ ih =>
    have same := congrArg ssa.SsaFunction.mod_atom first.1
    simp only [List.map_cons, same, ih]

/-- A change of either optimization flag has exactly the same normalized
FullSsa image, including linking and PCs. This projection models language
values and observable evaluation. Low-level tuple placement and transfer
of heap ownership are governed by their separate safety predicates. -/
theorem program_projection {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q) (external : Exports) :
    CoreToFullSsa.program p external = CoreToFullSsa.program q external := by
  have atoms := congrArg ssa.SsaProgram.atom_table rows.1
  change q.atom_table = p.atom_table at atoms
  have links := agree_links rows
  have code := funext (module_code rows)
  simp only [CoreToFullSsa.program, rows.module_ids, code, atoms, links.closures, links.exports,
    find_entry (layouts rows _)]

theorem projection_refines {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q)
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target)
    {World : Type} (runtime : Runtime World) (initial : State World) :
    ForwardRewrite.Refines runtime source target initial initial := by
  rw [program_projection rows external, after] at before
  cases Option.some.inj before
  exact ⟨fun _ trace => trace, fun fuel events _ done => ⟨fuel, events, done, rfl⟩⟩

end BeamcProofs.Opt.Extracted.EscapeFlags
