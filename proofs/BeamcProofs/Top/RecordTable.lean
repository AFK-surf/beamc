import BeamcProofs.Top.LiftRecordRows
import BeamcProofs.Top.LiftRecordLiteral
import BeamcProofs.Top.LiftAtomSite
import BeamcProofs.Top.NarrowFacts
import BeamcProofs.Top.DecodeProj
import BeamcProofs.Sim.BeamToSsa.LiftProgram
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtPrims
import BeamcProofs.Top.FragmentFlags

/-! # Both sides read one record table (`RECORD-LAYOUT`)

The linked row of a record creation reads the program's record table (`ExtCtx.layout`), the source reads the
modules' `Recs` declarations: its own module's (`Context.layoutNamed`) or, for a `{M, N}` id, every module's
(`RealLift.records`). `LiftRecordRows.prepared_records` says the table is those declarations, so the two
readings agree (`external_layout`, `local_layout`).

`Tabled` is what `first_untabled_module` (`check_narrow`) checks: each declaration has one default per field,
each default is absent, an integer, `[]` or an atom, and no two modules share a name. It looks at no opcode.
-/

namespace BeamcProofs.Top.RecordTable

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftRecordRows
open BeamcProofs.Top.LiftRecordFamilySites (RecordLayoutLinked)
open BeamcProofs.Top.LiftRecordLiteral (ExternalLayoutLinked)

set_option maxHeartbeats 1000000

/-- Every module's tables are in the certified build's shape, and no two modules share a name. -/
def Tabled (prog : BeamcCore.Lift.beam.BeamProgram) : Prop :=
  ∀ i (hi : i < prog.modules.val.length), DecodeProj.Untabled prog.modules.val i hi

theorem tabled_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) : Tabled prog := by
  obtain ⟨_, _, t, ht, tge, -⟩ := Narrow.check_narrow_ok' narrow
  exact DecodeProj.first_untabled_module_ok ht tge

/-! ## Lists -/

/-- Two lists of one length whose elements map to the same value, position by position. -/
theorem mapM_pointwise {α β γ : Type} {F : α → Option γ} {G : β → Option γ} :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      (∀ (j : Nat) a b, xs[j]? = some a → ys[j]? = some b → ∃ c, F a = some c ∧ G b = some c) →
      ∃ cs, xs.mapM F = some cs ∧ ys.mapM G = some cs
  | [], [], _, _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, each => by
    obtain ⟨c, fx, gy⟩ := each 0 x y rfl rfl
    obtain ⟨cs, fxs, gys⟩ := mapM_pointwise xs ys (by simpa using h) fun j a b ha hb => each (j + 1) a b ha hb
    exact ⟨c :: cs, by simp [List.mapM_cons, fx, fxs], by simp [List.mapM_cons, gy, gys]⟩

/-- Two lists of one length whose predicates agree position by position: the first hits are at one position. -/
theorem find_pointwise {α β : Type} {p : α → Bool} {q : β → Bool} :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      (∀ (j : Nat) a b, xs[j]? = some a → ys[j]? = some b → p a = q b) →
      (xs.find? p = none ∧ ys.find? q = none) ∨
        ∃ (j : Nat) (a : α) (b : β), xs[j]? = some a ∧ ys[j]? = some b ∧ xs.find? p = some a ∧ ys.find? q = some b
  | [], [], _, _ => .inl ⟨rfl, rfl⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, each => by
    have same := each 0 x y rfl rfl
    cases hit : p x with
    | true => exact .inr ⟨0, x, y, rfl, rfl, by simp [hit], by simp [← same, hit]⟩
    | false =>
      have miss : q y = false := same ▸ hit
      rcases find_pointwise xs ys (by simpa using h) (fun j a b ha hb => each (j + 1) a b ha hb) with
        ⟨l, r⟩ | ⟨j, a, b, ha, hb, l, r⟩
      · exact .inl ⟨by simp [hit, l], by simp [miss, r]⟩
      · exact .inr ⟨j + 1, a, b, ha, hb, by simp [hit, l], by simp [miss, r]⟩

/-- The first module that answers, when only module `k` can. -/
theorem findSome_only {γ : Type} {g : Nat → Option γ} {k : Nat} :
    ∀ n, k < n → (∀ j, j < n → j ≠ k → g j = none) → (List.range n).findSome? g = g k := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro inside others
    rw [List.range_succ, List.findSome?_append]
    by_cases last : k = n
    · subst last
      have before : (List.range k).findSome? g = none := by
        rw [List.findSome?_eq_none_iff]
        intro j hj
        have := List.mem_range.mp hj
        exact others j (by omega) (by omega)
      rw [before]
      cases h : g k <;> simp [h]
    · rw [ih (by omega) fun j hj ne => others j (by omega) ne]
      cases h : g k <;> simp [h, others n (by omega) (Ne.symm last)]

/-! ## One declaration -/

/-- The layout a record row stands for (`ExtCtx.layout`'s reading of the row it finds). -/
def rowLayout (literals : Array (Option FullVal)) (modAtom nameAtom : Nat) (r : ssa.SsaRecordDef) :
    Option RecordLayout := do
  if r.field_atoms.val.length ≠ r.field_defaults.val.length then none else
  let defaults ← (r.field_atoms.val.zip r.field_defaults.val).mapM fun (field, value) =>
    match value with
    | none => some (field.val, none)
    | some id => do return (field.val, some (← literals[id.val]?.join))
  let visibility := if r.exported then RecordVisibility.exportedFields else .privateFields
  return ⟨modAtom, nameAtom, visibility, defaults⟩

theorem layout_eq (ctx : CoreToFullSsa.ExtCtx) (modAtom nameAtom : Nat) :
    ctx.layout modAtom nameAtom =
      match ctx.records.find? fun r => r.mod_atom.val == modAtom && r.name_atom.val == nameAtom with
      | none => some none
      | some r => (rowLayout ctx.literals modAtom nameAtom r).map some := by
  unfold CoreToFullSsa.ExtCtx.layout
  cases found : ctx.records.find? (fun r => r.mod_atom.val == modAtom && r.name_atom.val == nameAtom) with
  | none => rfl
  | some r =>
    dsimp only
    unfold rowLayout
    by_cases wide : r.field_atoms.val.length ≠ r.field_defaults.val.length
    · rw [if_pos wide, if_pos wide]
      rfl
    · rw [if_neg wide, if_neg wide]
      cases (r.field_atoms.val.zip r.field_defaults.val).mapM (m := Option) _ <;> rfl

/-- The value of a placed node is the program link's literal. -/
private theorem placed_literal {core : ssa.SsaProgram} {pool : List ssa.LitNode}
    (grown : pool <+: core.literals.val) (small : pool.length < 2 ^ 32) {id : U32} {node : ssa.LitNode}
    (placed : Placed pool id node) {v : FullVal}
    (value : ∀ pre, CoreToFullSsa.literalNodeSpec core.records.val pre node = some v) :
    (CoreToFullSsa.literalTable core)[id.val]?.join = some v := by
  obtain ⟨k, idVal, found⟩ := placed
  have inside := (List.getElem?_eq_some_iff.mp found).1
  rw [Nat.mod_eq_of_lt (by omega)] at idVal
  obtain ⟨pre, -, -, slot⟩ := CoreToFullSsa.programLink_literal_slot (LiftRecordRows.grown_get grown found)
  rw [value pre] at slot
  rw [idVal]
  exact slot

/-- **A declaration and its row give one layout.** -/
theorem row_layout {core : ssa.SsaProgram} {link : Frontend.Linkage} {m : beam.BeamModule}
    {literals : List (Option FullVal)} {modAtom : U32} {map : List U32} {pool : List ssa.LitNode}
    (grown : pool <+: core.literals.val) (small : pool.length < 2 ^ 32)
    (linked : ∀ (i : Nat) (g : U32), map[i]? = some g → Frontend.atomId link m i = some g.val)
    {declared : beam.NativeRecordDef} {row : ssa.SsaRecordDef} (image : RowOf modAtom map pool declared row)
    (lens : declared.field_atoms.val.length = declared.field_defaults.val.length)
    (narrow : ∀ (j : Nat) d, declared.field_defaults.val[j]? = some d →
      DecodeProj.DefaultNarrow m.atoms.val.length d) (M N : Nat) :
    ∃ defaults, (declared.field_atoms.val.zip declared.field_defaults.val).mapM (fun (key, value) => do
        let field ← Frontend.atomId link m key.val
        let value ← match value with
          | none => some none
          | some value => (Frontend.immediate link m literals value).map some
        return (field, value)) = some defaults ∧
      rowLayout (CoreToFullSsa.literalTable core) M N row =
        some ⟨M, N, if declared.exported then .exportedFields else .privateFields, defaults⟩ := by
  have atomsLen := image.atomsLen
  have defaultsLen := image.defaultsLen
  obtain ⟨defaults, source, target⟩ := mapM_pointwise (γ := Nat × Option FullVal)
    (F := fun (p : U32 × Option beam.BeamArg) => do
      let field ← Frontend.atomId link m p.1.val
      let value ← match p.2 with
        | none => some none
        | some value => (Frontend.immediate link m literals value).map some
      return (field, value))
    (G := fun (p : U32 × Option U32) =>
      match p.2 with
      | none => some (p.1.val, none)
      | some id => do return (p.1.val, some (← (CoreToFullSsa.literalTable core)[id.val]?.join)))
    (declared.field_atoms.val.zip declared.field_defaults.val)
    (row.field_atoms.val.zip row.field_defaults.val)
    (by simp only [List.length_zip]; omega) (by
      rintro j ⟨key, value⟩ ⟨atom, id⟩ sourceAt targetAt
      obtain ⟨keyAt, valueAt⟩ := List.getElem?_zip_eq_some.mp sourceAt
      obtain ⟨atomAt, idAt⟩ := List.getElem?_zip_eq_some.mp targetAt
      obtain ⟨atom', id', mapped, atomAt', idAt', default⟩ := image.fields j key value keyAt valueAt
      obtain rfl := Option.some.inj (atomAt.symm.trans atomAt')
      obtain rfl := Option.some.inj (idAt.symm.trans idAt')
      have field := linked _ _ mapped
      have allowed := narrow j value valueAt
      cases value with
      | none =>
        obtain rfl : id = none := default
        exact ⟨(atom.val, none), by simp [field], rfl⟩
      | some value =>
        cases value with
        | LiteralInt v =>
          obtain ⟨at_, node, rfl, placed, leaf⟩ := default
          have found := placed_literal grown small placed (v := .int v.val) (fun pre => by
            generalize v.val = x at leaf ⊢
            cases leaf <;> rfl)
          exact ⟨(atom.val, some (.int v.val)), by simp [field, Frontend.immediate], by simp [found]⟩
        | Atom a =>
          obtain ⟨at_, g, rfl, mappedValue, placed⟩ := default
          have found := placed_literal grown small placed (v := .atom g.val) (fun pre => rfl)
          exact ⟨(atom.val, some (.atom g.val)),
            by simp [field, Frontend.immediate, linked _ _ mappedValue], by simp [found]⟩
        | Nil =>
          obtain ⟨at_, rfl, placed⟩ := default
          have found := placed_literal grown small placed (v := .nil) (fun pre => rfl)
          exact ⟨(atom.val, some .nil), by simp [field, Frontend.immediate], by simp [found]⟩
        | _ => exact allowed.elim)
  refine ⟨defaults, source, ?_⟩
  have even : ¬ row.field_atoms.val.length ≠ row.field_defaults.val.length := by omega
  unfold rowLayout
  rw [if_neg even]
  have target' : (row.field_atoms.val.zip row.field_defaults.val).mapM (fun (field, value) =>
      match value with
      | none => some (field.val, none)
      | some id => do return (field.val, some (← (CoreToFullSsa.literalTable core)[id.val]?.join))) =
      some defaults := target
  rw [target', image.exported]
  rfl

/-! ## One module, then the program -/

/-- What a module (or the program) answers for a record, against the row found in its part of the table. -/
def Answers (literals : Array (Option FullVal)) (M N : Nat) (found : Option ssa.SsaRecordDef)
    (answer : Option RecordLayout) : Prop :=
  match found with
  | none => answer = none
  | some row => ∃ layout, answer = some layout ∧ rowLayout literals M N row = some layout

/-- The rows of record `(M, N)`. -/
def isRow (M N : Nat) (r : ssa.SsaRecordDef) : Bool := r.mod_atom.val == M && r.name_atom.val == N

/-- **One module.** Its rows of record `(M, N)` against its own declaration of `N`, when it is `M`. -/
theorem part_answers {core : ssa.SsaProgram} {ctx : Frontend.Context} {modAtom : U32} {map : List U32}
    {pool : List ssa.LitNode} (grown : pool <+: core.literals.val) (small : pool.length < 2 ^ 32)
    (linked : ∀ (i : Nat) (g : U32), map[i]? = some g → Frontend.atomId ctx.link ctx.module i = some g.val)
    (own : ctx.modAtom = modAtom.val) {part : List ssa.SsaRecordDef}
    (image : PartOf modAtom map pool ctx.module part)
    (narrow : ∀ j < ctx.module.records.val.length, DecodeProj.RecordNarrow ctx.module j) (M N : Nat) :
    Answers (CoreToFullSsa.literalTable core) M N (part.find? (isRow M N))
      (if ctx.modAtom = M then ctx.layoutNamed N else none) := by
  obtain ⟨width, rows⟩ := image
  by_cases here : ctx.modAtom = M
  · rw [if_pos here]
    have agree : ∀ (j : Nat) (a : beam.NativeRecordDef) (b : ssa.SsaRecordDef),
        ctx.module.records.val[j]? = some a → part[j]? = some b →
        (Frontend.atomId ctx.link ctx.module a.name_atom.val == some N) = isRow M N b := by
      intro j a b ha hb
      obtain ⟨row, rowAt, rowImage⟩ := rows j a ha
      obtain rfl := Option.some.inj (hb.symm.trans rowAt)
      rw [linked _ _ rowImage.nameAtom]
      have modIs : b.mod_atom.val = M := by rw [rowImage.modAtom, ← own, here]
      simp [isRow, modIs]
    rcases find_pointwise ctx.module.records.val part width.symm agree with ⟨noDecl, noRow⟩ |
      ⟨j, a, b, ha, hb, decl, rowFound⟩
    · rw [noRow]
      show ctx.layoutNamed N = none
      unfold Frontend.Context.layoutNamed
      rw [noDecl]
      rfl
    · rw [rowFound]
      obtain ⟨row, rowAt, rowImage⟩ := rows j a ha
      obtain rfl := Option.some.inj (hb.symm.trans rowAt)
      obtain ⟨inside, aEq⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨_, _, lens, _, fields⟩ := narrow j inside
      rw [aEq] at lens fields
      obtain ⟨defaults, source, target⟩ := row_layout (literals := ctx.literals) grown small linked rowImage lens
        (fun k d dAt => by
          have kIn := (List.getElem?_eq_some_iff.mp dAt).1
          obtain ⟨_, _, d', dAt', ok⟩ := fields k (by omega)
          obtain rfl := Option.some.inj (dAt.symm.trans dAt')
          exact ok) M N
      refine ⟨_, ?_, target⟩
      unfold Frontend.Context.layoutNamed
      rw [decl]
      refine (congrArg (fun found => Option.bind found fun defaults => some
        (⟨ctx.modAtom, N, if a.exported then .exportedFields else .privateFields, defaults⟩ : RecordLayout))
        source).trans ?_
      simp [here]
  · rw [if_neg here]
    have missing : part.find? (isRow M N) = none := by
      rw [List.find?_eq_none]
      intro b hb
      obtain ⟨j, bAt⟩ := List.mem_iff_getElem?.mp hb
      have jIn := (List.getElem?_eq_some_iff.mp bAt).1
      obtain ⟨row, rowAt, rowImage⟩ := rows j _ (List.getElem?_eq_getElem (by omega))
      obtain rfl := Option.some.inj (bAt.symm.trans rowAt)
      have modIs : b.mod_atom.val ≠ M := by rw [rowImage.modAtom, ← own]; exact here
      simp [isRow, modIs]
    rw [missing]
    show (none : Option RecordLayout) = none
    rfl

/-- **The program.** The first row in the whole table against the first module that answers. -/
theorem flatten_answers {literals : Array (Option FullVal)} {M N : Nat} :
    ∀ (parts : List (List ssa.SsaRecordDef)) (g : Nat → Option RecordLayout),
      (∀ (k : Nat) part, parts[k]? = some part → Answers literals M N (part.find? (isRow M N)) (g k)) →
      Answers literals M N (parts.flatten.find? (isRow M N)) ((List.range parts.length).findSome? g)
  | [], g, _ => by
    show (none : Option RecordLayout) = none
    rfl
  | part :: parts, g, each => by
    have first := each 0 part rfl
    have rest := flatten_answers parts (g ∘ Nat.succ) fun k p h => each (k + 1) p h
    rw [List.flatten_cons, List.find?_append, List.length_cons, List.range_succ_eq_map, List.findSome?_cons,
      List.findSome?_map]
    cases found : part.find? (isRow M N) with
    | none =>
      rw [found] at first
      have silent : g 0 = none := first
      rw [silent, Option.none_or]
      exact rest
    | some row =>
      rw [found] at first
      obtain ⟨layout, answer, value⟩ := first
      rw [answer, Option.some_or]
      exact ⟨layout, rfl, value⟩

/-! ## At a placement -/

/-- Each module of the program: its context, its part of the table, and their agreement. -/
theorem table_parts {core : ssa.SsaProgram} (real : RealLift core) (tabled : Tabled real.beam)
    (nonempty : real.plan.ctx.funcs.val ≠ []) :
    ∃ parts : List (List ssa.SsaRecordDef), core.records.val = parts.flatten ∧
      parts.length = real.beam.modules.val.length ∧
      ∀ (k : Nat) m, real.beam.modules.val[k]? = some m → ∃ ctx : Frontend.Context,
        Frontend.moduleContext real.link m (moduleLiterals real.link real.beam.modules.val k) = some ctx ∧
        ∀ (M N : Nat) part, parts[k]? = some part →
          Answers (CoreToFullSsa.literalTable core) M N (part.find? (isRow M N))
            (if ctx.modAtom = M then ctx.layoutNamed N else none) := by
  have preparedWith : BeamcCore.Lift.ssa.program.lift_prepare_with_on_load real.beam false =
      ok (.Ok real.plan) := by
    have h := real.prepares
    unfold BeamcCore.Lift.ssa.program.lift_prepare at h
    exact h
  obtain ⟨plan', prepared', _, functions, _, recordsEq, _⟩ := LiftProgram.lift_program_tables real.lifts
  have samePlan : plan' = real.plan := by
    rw [real.prepares] at prepared'
    have e := Result.ok_injective prepared'
    injection e with e
    exact e.symm
  subst samePlan
  obtain ⟨grown, fits⟩ := LiftProgram.lift_program_functions_pool functions
  obtain ⟨parts, flat, width, image⟩ := prepared_records preparedWith
  refine ⟨parts, by rw [recordsEq]; exact flat, width, ?_⟩
  intro k m atK
  obtain ⟨mc, part, atCtx, partAt, partImage⟩ := image k m atK
  have linked : ∀ (i : Nat) (g : U32), mc.atom_map.val[i]? = some g →
      Frontend.atomId real.link m i = some g.val := fun i g mapped =>
    RealLift.atomMap_linked real real.linkNames atK atCtx mapped
  have ownAtom := linked 0 mc.mod_atom (NarrowFacts.prepared_mod_atoms preparedWith mc (List.mem_of_getElem? atCtx))
  obtain ⟨ctx, ctxOf⟩ : ∃ ctx, Frontend.moduleContext real.link m
      (moduleLiterals real.link real.beam.modules.val k) = some ctx := by
    unfold Frontend.moduleContext
    rw [ownAtom]
    exact ⟨_, rfl⟩
  obtain ⟨sameLink, sameModule⟩ := LiftAtomSite.moduleContext_fields ctxOf
  have own : ctx.modAtom = mc.mod_atom.val := by
    unfold Frontend.moduleContext at ctxOf
    rw [ownAtom] at ctxOf
    exact congrArg (·.modAtom) (Option.some.inj ctxOf).symm
  refine ⟨ctx, ctxOf, ?_⟩
  intro M N part' partAt'
  obtain rfl := Option.some.inj (partAt.symm.trans partAt')
  obtain ⟨inside, mEq⟩ := List.getElem?_eq_some_iff.mp atK
  have tables := (tabled k inside).1
  rw [mEq] at tables
  exact part_answers grown (fits nonempty) (by rw [sameLink, sameModule]; exact linked) own
    (by rw [sameModule]; exact partImage) (by rw [sameModule]; exact tables.records) M N

/-- **`RECORD-LAYOUT` for `{M, N}` ids**, at every placement of a program whose tables the certified build
accepts. -/
theorem external_layout {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (tabled : Tabled real.beam) {s t : Frame}
    (site : FramePlacement core s t) : ExternalLayoutLinked real site := by
  obtain ⟨plan, info, prepared, member, -, -, -⟩ := site.lifted.origin _ setting.prog
  have samePlan : plan = real.plan := by
    have h := prepared.symm.trans real.prepares
    have e := Result.ok_injective h
    injection e
  subst samePlan
  have preparedWith : BeamcCore.Lift.ssa.program.lift_prepare_with_on_load real.beam false =
      ok (.Ok real.plan) := by
    have h := real.prepares
    unfold BeamcCore.Lift.ssa.program.lift_prepare at h
    exact h
  have progEq : real.plan.prog = real.beam := LiftProgram.prepared_program preparedWith
  obtain ⟨parts, flat, width, each⟩ := table_parts real tabled (List.ne_nil_of_mem member)
  -- the module `k`'s answer in `programRecords`
  let g : Nat → Nat → Nat → Option RecordLayout := fun M N i => do
    let m ← real.beam.modules.val[i]?
    let ctx ← Frontend.moduleContext real.link m (moduleLiterals real.link real.beam.modules.val i)
    if ctx.modAtom = M then ctx.layoutNamed N else none
  have records : ∀ M N, real.records M N = (List.range parts.length).findSome? (g M N) := by
    intro M N
    unfold RealLift.records LiftSourceNames.programRecords
    rw [progEq, width]
  have answer : ∀ (M N k : Nat) m, real.beam.modules.val[k]? = some m → ∀ ctx,
      Frontend.moduleContext real.link m (moduleLiterals real.link real.beam.modules.val k) = some ctx →
      g M N k = if ctx.modAtom = M then ctx.layoutNamed N else none := by
    intro M N k m atK ctx ctxOf
    show (real.beam.modules.val[k]?).bind _ = _
    rw [atK, Option.bind_some]
    show (Frontend.moduleContext real.link m _).bind _ = _
    rw [ctxOf, Option.bind_some]
  intro M N
  refine ⟨?_, ?_⟩
  · have total := flatten_answers (literals := CoreToFullSsa.literalTable core) (M := M) (N := N) parts (g M N)
      fun k part partAt => by
        have inside : k < real.beam.modules.val.length := by
          rw [← width]; exact (List.getElem?_eq_some_iff.mp partAt).1
        have atK := List.getElem?_eq_getElem inside
        obtain ⟨ctx, ctxOf, agrees⟩ := each k _ atK
        rw [answer M N k _ atK ctx ctxOf]
        exact agrees M N part partAt
    rw [← records, ← flat] at total
    rw [layout_eq]
    show (match core.records.val.find? (isRow M N) with
      | none => some none
      | some r => (rowLayout (CoreToFullSsa.literalTable core) M N r).map some) = _
    cases found : core.records.val.find? (isRow M N) with
    | none =>
      rw [found] at total
      have silent : real.records M N = none := total
      rw [silent]
    | some row =>
      rw [found] at total
      obtain ⟨layout, is, value⟩ := total
      rw [is]
      simp only [value, Option.map_some]
  · intro own
    obtain ⟨k, atK, ctxOf⟩ := site.contextOrigin _ setting.prog
    have atK : real.beam.modules.val[k]? = some site.lifted.input.m := atK
    have inside := (List.getElem?_eq_some_iff.mp atK).1
    -- no other module has this module's atom: the atoms are the modules' names
    have nameOf : ∀ (j : Nat) m ctx, real.beam.modules.val[j]? = some m →
        Frontend.moduleContext real.link m (moduleLiterals real.link real.beam.modules.val j) = some ctx →
        real.link.names[ctx.modAtom]? = some m.«name» := by
      intro j m ctx atJ of
      unfold Frontend.moduleContext at of
      obtain ⟨atom, atomOf, rest⟩ := Option.bind_eq_some_iff.mp of
      obtain rfl := Option.some.inj rest
      obtain ⟨text, textAt, named⟩ := Frontend.atomId_resolves atomOf
      obtain ⟨jIn, mEq⟩ := List.getElem?_eq_some_iff.mp atJ
      have first := (tabled j jIn).1.moduleAtom
      rw [mEq] at first
      rw [first] at textAt
      obtain rfl := Option.some.inj textAt
      exact named
    have others : ∀ j, j < parts.length → j ≠ k → g M N j = none := by
      intro j jIn ne
      have jIn' : j < real.beam.modules.val.length := by omega
      have atJ := List.getElem?_eq_getElem jIn'
      obtain ⟨ctx, ofJ, -⟩ := each j _ atJ
      rw [answer M N j _ atJ ctx ofJ, if_neg]
      intro same
      have nameJ := nameOf j _ ctx atJ ofJ
      have nameK := nameOf k _ site.context atK ctxOf
      rw [same, own, nameK] at nameJ
      have equal := Option.some.inj nameJ
      have kEq := (List.getElem?_eq_some_iff.mp atK).2
      rcases Nat.lt_or_gt_of_ne ne with lt | gt
      · exact (tabled j jIn').2 k inside lt (by rw [kEq]; exact equal)
      · exact (tabled k inside).2 j jIn' gt (by rw [kEq]; exact equal.symm)
    rw [records, findSome_only _ (by omega) others, answer M N k _ atK site.context ctxOf, if_pos own.symm]

/-- **`RECORD-LAYOUT`** for a local creation: the table's row is the module's own declaration. -/
theorem local_layout {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (tabled : Tabled real.beam) {s t : Frame}
    (site : FramePlacement core s t) : RecordLayoutLinked site := by
  have external := external_layout setting tabled site
  intro arg layout st r keys declared run
  unfold Frontend.Context.recordLayout at declared
  cases arg with
  | Atom i =>
    dsimp only at declared
    split at declared
    · simp at declared
    · rename_i notAny
      obtain ⟨nameAtom, named, declared⟩ := Option.bind_eq_some_iff.mp declared
      have ownModule := site.sameModule
      rw [ownModule] at notAny
      -- the lifter's id: this module's atom and the atom map's entry
      unfold BeamcCore.Lift.ssa.lift.FnLift.record_ref at run
      simp only [lift, bind_ok] at run
      obtain ⟨text, textRead, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
      obtain ⟨any, anyRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
      obtain ⟨textIn, textEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ textRead
      cases any with
      | true =>
        exfalso
        apply notAny
        have same : text = "_" := Loader.str_eq_true "_" anyRun (by first | rfl | decide +kernel) rfl
        rw [← same, textEq, ← BeamcProofs.Ssa.cast_usize i, List.getElem?_eq_getElem textIn]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨g, nameRead, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
        cases Result.ok_injective run
        obtain ⟨nameIn, nameEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ nameRead
        have mapped : site.lifted.input.mc.atom_map.val[i.val]? = some g := by
          rw [nameEq, ← BeamcProofs.Ssa.cast_usize i, List.getElem?_eq_getElem nameIn]
        have linkedName := LiftAtomSite.placement_atoms setting site mapped
        have nameIs : nameAtom = g.val := by
          have h : Frontend.atomId site.context.link site.context.module i.val = some nameAtom := by
            have h := named
            simp only [Frontend.Context.atom] at h
            exact h
          exact Option.some.inj (h.symm.trans linkedName)
        have modIs : site.lifted.input.mc.mod_atom.val = site.context.modAtom := by
          obtain ⟨plan, info, prepared, _, _, atCtx, -⟩ := site.lifted.origin _ setting.prog
          have first := NarrowFacts.prepared_mod_atoms (d := false)
            (by unfold BeamcCore.Lift.ssa.program.lift_prepare at prepared; exact prepared) _
            (List.mem_of_getElem? atCtx)
          have linkedMod := LiftAtomSite.placement_atoms setting site first
          obtain ⟨k, -, ctxOf⟩ := site.contextOrigin _ setting.prog
          obtain ⟨sameLink, sameMod⟩ := LiftAtomSite.moduleContext_fields ctxOf
          rw [sameLink, sameMod] at linkedMod
          unfold Frontend.moduleContext at ctxOf
          rw [linkedMod] at ctxOf
          have := Option.some.inj ctxOf
          rw [← this]
        obtain ⟨table, ownTable⟩ := external site.context.modAtom nameAtom
        rw [← ownTable rfl, declared] at table
        rw [nameIs, ← modIs] at table
        exact CoreToFullSsa.putRecordExt_local table
  | _ => simp at declared

end BeamcProofs.Top.RecordTable
