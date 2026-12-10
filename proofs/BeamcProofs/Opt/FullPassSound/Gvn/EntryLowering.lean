import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.FullPassSound.Gvn.EntryCalls
/-
  Every reachable entry of a verified function receives its arguments.

  In the reference lowering of a program, the code of every function stays
  in its own PC interval, so only the function's own edges reach its base,
  and they write its entry parameters. A direct call or a closure that
  enters the base resolves, through the function table, to the function
  itself, and the lowering checked the argument count against its
  parameter types, which a verified function has as many of as entry
  parameters. The export table is not checked by the lowering, so its
  arity is the one remaining premise.
-/

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa (blockPc slot)
open Extracted.CoreToFullSsa.Internal (placeFunctions moduleLayout findEntry captureCounts)

/-- Every function of the table sits at the index of its own id. -/
def FunctionIds (core : ssa.SsaProgram) : Prop :=
  ∀ (i : Nat) (g : ssa.SsaFunction), core.functions.val[i]? = some g → g.id.val = i

/-- Every export that enters a placement of the function takes at least as
many arguments as it has entry parameters. -/
def ExportArity (core : ssa.SsaProgram) (program : Program) (f : ssa.SsaFunction) : Prop :=
  ∀ base, (f, base) ∈ moduleLayout core f.mod_atom.val →
    ExportsFill ⟨f.mod_atom.val, base⟩ (entryArity f) program.exports

/-- Replacing a function by one with the same id keeps every function at
its own id. -/
theorem FunctionIds.set {core : ssa.SsaProgram} (ids : FunctionIds core) {fi : Usize}
    {f f' : ssa.SsaFunction} (sourceAt : core.functions.val[fi.val]? = some f) (sameId : f'.id = f.id) :
    FunctionIds { core with functions := core.functions.set fi f' } := by
  intro i g row
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set] at row
  split at row
  · rename_i here
    split at row
    · cases Option.some.inj row
      rw [sameId, ids fi.val f sourceAt, here]
    · cases row
  · exact ids i g row

section Resolution

variable {core : ssa.SsaProgram} {external : Exports} {program : Program} {f : ssa.SsaFunction} {base : Nat}

private theorem own_row (ids : FunctionIds core) {g : ssa.SsaFunction} (member : g ∈ core.functions.val) :
    core.functions.val[g.id.val]? = some g := by
  obtain ⟨j, inside, at_⟩ := List.mem_iff_getElem.mp member
  have row : core.functions.val[j]? = some g := by rw [List.getElem?_eq_getElem inside, at_]
  rw [ids j g row]
  exact row

/-- A function id resolved to the base of a placed function names that
function. -/
private theorem resolved_at_base (lowered : Extracted.CoreToFullSsa.program core external = some program)
    (ids : FunctionIds core) {m : Nat} (located : (f, base) ∈ moduleLayout core m) {id : ssa.FuncId}
    {g : ssa.SsaFunction} (row : core.functions.val[id.val]? = some g)
    (address : findEntry (moduleLayout core m) id = some base) : g = f := by
  obtain ⟨h, placed, sameId⟩ := Extracted.CoreToFullSsa.findEntry_some_mem address
  have same := layout_same_base lowered placed located
  subst same
  have own := own_row ids (layout_member located).1
  rw [sameId, row] at own
  exact Option.some.inj own

theorem callee_at_base (lowered : Extracted.CoreToFullSsa.program core external = some program)
    (ids : FunctionIds core) (located : (f, base) ∈ moduleLayout core f.mod_atom.val) {id : ssa.FuncId}
    {callee : ssa.SsaFunction} {target : Nat}
    (found : (Extracted.CoreToFullSsa.programLink core).callee id = some (callee, target))
    (sameModule : callee.mod_atom.val = f.mod_atom.val) (at_ : target = base) : callee = f := by
  change (do
    let candidate ← core.functions.val[id.val]?
    if candidate.id.val ≠ id.val then none else
      let address ← findEntry (moduleLayout core candidate.mod_atom.val) id
      some (candidate, address)) = some (callee, target) at found
  cases row : core.functions.val[id.val]? with
  | none => rw [row] at found; cases found
  | some candidate =>
    rw [row] at found
    by_cases same : candidate.id.val = id.val
    · cases address : findEntry (moduleLayout core candidate.mod_atom.val) id with
      | none => simp [same, address] at found
      | some loc =>
        have equal : (candidate, loc) = (callee, target) := by simpa [same, address] using found
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
        subst at_
        rw [sameModule] at address
        exact resolved_at_base lowered ids located row address
    · simp [same] at found

theorem closure_at_base (lowered : Extracted.CoreToFullSsa.program core external = some program)
    (ids : FunctionIds core) {m : Nat} (located : (f, base) ∈ moduleLayout core m) {index : Nat}
    {entry : LocalFunEntry} (found : (Extracted.CoreToFullSsa.programLink core).funs m index = some entry)
    (at_ : entry.pc = base) :
    entry.signature.arity + entry.signature.captures = f.param_types.val.length := by
  let captures := captureCounts core
  let resolve (g : ssa.SsaFunction) : Option LocalFunEntry := do
    if g.id.val ≠ index ∨ g.mod_atom.val ≠ m then none else
      let n ← captures.lookup index
      if n > g.param_types.val.length then none else
        match g.conv with
        | .UnboxedWorker => none
        | .Boxed => do
          let pc ← findEntry (moduleLayout core m) g.id
          some ⟨pc, ⟨g.param_types.val.length - n, n⟩⟩
  change (do let g ← core.functions.val[index]?; resolve g : Option LocalFunEntry) = some entry at found
  cases row : core.functions.val[index]? with
  | none => rw [row] at found; cases found
  | some g =>
    rw [row] at found
    change resolve g = some entry at found
    unfold resolve at found
    split at found
    · cases found
    · rename_i named
      have sameId : g.id.val = index := by
        by_contra differs
        exact named (.inl differs)
      cases number : captures.lookup index with
      | none => rw [number] at found; cases found
      | some count =>
        rw [number] at found
        change (if count > g.param_types.val.length then none else _) = some entry at found
        split at found
        · cases found
        · rename_i fits
          cases conv : g.conv with
          | UnboxedWorker => rw [conv] at found; cases found
          | Boxed =>
            rw [conv] at found
            cases address : findEntry (moduleLayout core m) g.id with
            | none => rw [address] at found; cases found
            | some pc =>
              rw [address] at found
              have same : (⟨pc, ⟨g.param_types.val.length - count, count⟩⟩ : LocalFunEntry) = entry :=
                Option.some.inj found
              subst same
              dsimp only at at_ ⊢
              subst at_
              have rowId : core.functions.val[g.id.val]? = some g := by rw [sameId]; exact row
              cases resolved_at_base lowered ids located rowId address
              omega

end Resolution

section Fills

variable {core : ssa.SsaProgram} {external : Exports} {program : Program} {f : ssa.SsaFunction} {base : Nat}

theorem lowered_closures_fill (lowered : Extracted.CoreToFullSsa.program core external = some program)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (ids : FunctionIds core)
    (located : (f, base) ∈ moduleLayout core f.mod_atom.val) :
    ClosuresFill ⟨f.mod_atom.val, base⟩ (entryArity f) program.funs := by
  intro m index entry found at_
  have point := Point.mk.inj at_
  rw [(Extracted.CoreToFullSsa.program_tables lowered).2] at found
  rw [point.1] at found
  rw [closure_at_base lowered ids located found point.2, verified_entry_arity accepted]

/-- The code of the lowered program enters a verified function's base only
with its entry arguments. -/
theorem lowered_code_fills (lowered : Extracted.CoreToFullSsa.program core external = some program)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (ids : FunctionIds core) (located : (f, base) ∈ moduleLayout core f.mod_atom.val)
    {m pc : Nat} {block : Block} (read : (program.blocks m)[pc]? = some block) :
    CodeFills ⟨f.mod_atom.val, base⟩ (entryArity f) m pc block := by
  obtain ⟨g, bg, code, _, moduleG, locatedG, resolve, link, low, atOffset⟩ :=
    linked_reference_pc_origin lowered read
  subst moduleG
  have contains : code.cfg.contains pc := by
    change bg ≤ pc ∧ pc < bg + code.compiled.size
    have := (Array.getElem?_eq_some_iff.mp atOffset).1
    omega
  have edge {next : Nat} {writes : List Nat} (member : (next, writes) ∈ referenceSuccessors pc block) :
      code.cfg.edge pc next writes := by
    change (next, writes) ∈ (match (program.blocks g.mod_atom.val)[pc]? with
      | none => []
      | some (.prim body) => primitiveSuccessors pc [] body
      | some (.control term) => controlSuccessors pc [] term
      | some (.ext body) => extSuccessors pc [] body)
    rw [read]
    cases block <;> exact member
  -- A successor at the base of `f` puts `pc` inside `f`, at that base.
  have owner {next : Nat} {writes : List Nat} (member : (next, writes) ∈ referenceSuccessors pc block)
      (at_ : (⟨g.mod_atom.val, next⟩ : Point) = ⟨f.mod_atom.val, base⟩) : g = f ∧ bg = base := by
    obtain ⟨sameModule, rfl⟩ := Point.mk.inj at_
    have inside := code.closed.successor contains (edge member)
    change bg ≤ next ∧ next < bg + code.compiled.size at inside
    rw [sameModule] at locatedG
    exact placeFunctions_owner locatedG located (layout_nonempty lowered located) inside.1
      (by rw [code.end_pc]; exact inside.2)
  refine ⟨fun next writes member at_ k below => ?_, fun writes member at_ => ?_, fun {target args mode} call at_ => ?_⟩
  · obtain ⟨sameF, sameB⟩ := owner member at_
    obtain ⟨-, atBase⟩ := Point.mk.inj at_
    rw [← sameF] at below accepted fits
    have arity : entryArity g = code.entry.params.val.length := by simp [entryArity, code.entryRead]
    rw [arity] at below
    have site : ReferenceWriteSite g bg (code.entry.params.val[k]'below) next :=
      ⟨0, 0, code.entry, code.entry.params.val, by rw [← List.head?_eq_getElem?]; exact code.entryRead,
        rfl, List.getElem_mem below, by simp [blockPc]; omega⟩
    have written := code.site_written contains (edge member) site
    rwa [verified_entry_slot accepted fits code.entryRead below] at written
  · obtain ⟨-, sameB⟩ := owner member at_
    obtain ⟨-, atBase⟩ := Point.mk.inj at_
    omega
  · obtain ⟨blk, read', located'⟩ := code.instruction_location contains
    rw [read] at read'
    cases Option.some.inj read'
    have direct := located'.direct_arity link resolve
    obtain ⟨sameModule, rfl⟩ := Point.mk.inj at_
    rcases call with rfl | ⟨params, rfl⟩ <;>
    · obtain ⟨id, callee, found, calleeModule, count⟩ := direct
      cases callee_at_base lowered ids located found (calleeModule.trans sameModule) rfl
      rw [verified_entry_arity accepted, count]

/-- **A verified function's entries are filled.** In the reference lowering
of a program whose function table keeps each function at its own id, every
reachable entry of a verified function receives at least its entry
arguments, given that the exports entering it do. -/
theorem lowered_entry_readable (lowered : Extracted.CoreToFullSsa.program core external = some program)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (ids : FunctionIds core) (exports : ExportArity core program f) :
    FunctionEntryReadable core program f := by
  intro base located World runtime process args callers reachable
  have filled := entry_filled (exports base located) (lowered_closures_fill lowered accepted ids located)
    (fun _ _ _ read => lowered_code_fills lowered accepted fits ids located read)
    (fun _ _ _ read => reference_code_shape lowered read)
    (fun _ reached => empty_reference_handlers lowered reached) reachable
  change entryArity f ≤ args.length
  by_contra short
  have defined := filled.1 rfl args.length (by omega)
  simp [State.initial] at defined

/-- **`ExportArity` from the tables.** The export rows that name the
function's index carry its parameter count, and the external resolver places
no function in its module. -/
theorem export_arity_of_table (lowered : Extracted.CoreToFullSsa.program core external = some program)
    (ids : FunctionIds core) {fi : Usize} (sourceAt : core.functions.val[fi.val]? = some f)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (tableArity : ∀ m n a id, (Extracted.CoreToFullSsa.programLink core).exportId m n a = some id →
      id.val = fi.val → ∀ g, core.functions.val[fi.val]? = some g → a = g.param_types.val.length)
    (externalNone : ∀ n a pc, external f.mod_atom.val n a = .function pc → False) :
    ExportArity core program f := by
  intro base located m n count pc found at_
  obtain ⟨sameModule, atBase⟩ := Point.mk.inj at_
  subst sameModule atBase
  rw [reference_export_table lowered] at found
  simp only at found
  split at found
  · rename_i id named
    cases address : findEntry (moduleLayout core f.mod_atom.val) id with
    | none => simp [address] at found
    | some loc =>
      have same : loc = pc := Export.function.inj (by simpa [address] using found)
      subst same
      obtain ⟨h, placed, sameId⟩ := Extracted.CoreToFullSsa.findEntry_some_mem address
      cases layout_same_base lowered placed located
      have counted := tableArity _ _ _ id named (sameId.symm.trans (ids fi.val f sourceAt)) f sourceAt
      rw [verified_entry_arity accepted]
      omega
  · exact (externalNone _ _ _ found).elim

end Fills

end BeamcProofs.Opt.FullPassSound.Gvn
