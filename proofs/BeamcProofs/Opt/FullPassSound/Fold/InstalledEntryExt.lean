import BeamcProofs.Opt.FullPassSound.Fold.InstalledEntry
import BeamcProofs.Opt.Extracted.CoreToFullSsaLink

/-!
# Entry code of the full-form translation

The counterparts of `fold_direct_code`, `fold_export_code` and
`fold_closure_code` for `programExt`: a function reached through the link
tables (a direct callee, an export, a local closure) reads its translated rows
(`ExtFunctionCode`) at the address the tables give. The placement facts are
the shared ones (`named_entry_placement`, `export_declared_of_table`,
`closure_declared_of_funs`); only the code comes from `programExt_function_code`.
-/

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open Extracted.CoreToFullSsa (ExtFunctionCode programExt programExt_function_code)

open Lean Elab Tactic in
local elab "coreLayout% " helper:ident : term => do
  let decl := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore decl (decl.append helper.getId))

private abbrev moduleLayout := coreLayout% moduleLayout
private abbrev findEntry := coreLayout% findEntry

variable {core : ssa.SsaProgram} {external : Exports} {program : Program}

/-- The function a layout entry names reads its translated rows there. -/
theorem ext_named_entry_code {id : ssa.FuncId} {m pc : Nat}
    (built : programExt (funIndex := none) core external = some program)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (found : findEntry (moduleLayout core m) id = some pc) :
    ∃ (f : ssa.SsaFunction) (code : ExtFunctionCode program f pc),
      core.functions.val[id.val]? = some f ∧ f.mod_atom.val = m ∧
      code.link = CoreToFullSsa.programLink (funIndex := none) core ∧ code.names = .ofProgram core ∧
      InstalledCodePlacement core f pc := by
  obtain ⟨f, atFunction, moduleAt, placed⟩ := named_entry_placement indexed found
  obtain ⟨code, link, names⟩ := programExt_function_code built (List.mem_of_getElem? atFunction) placed
  exact ⟨f, code, atFunction, moduleAt, link, names, placed⟩

/-- A direct callee reads its translated rows at its linked entry. -/
theorem ext_direct_code {id : ssa.FuncId} {f : ssa.SsaFunction} {pc : Nat}
    (built : programExt (funIndex := none) core external = some program)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (found : (CoreToFullSsa.programLink (funIndex := none) core).callee id = some (f, pc)) :
    ∃ code : ExtFunctionCode program f pc,
      code.link = CoreToFullSsa.programLink (funIndex := none) core ∧ code.names = .ofProgram core ∧
      InstalledCodePlacement core f pc := by
  change (do
    let candidate ← core.functions.val[id.val]?
    if candidate.id.val ≠ id.val then none else
      let address ← findEntry (moduleLayout core candidate.mod_atom.val) id
      some (candidate, address)) = some (f, pc) at found
  obtain ⟨candidate, atCandidate, decoded⟩ := Option.bind_eq_some_iff.mp found
  split at decoded
  · cases decoded
  · obtain ⟨address, atAddress, same⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨sameFn, samePc⟩ := Prod.mk.inj (Option.some.inj same)
    subst candidate address
    obtain ⟨named, code, atRow, _, link, names, placed⟩ := ext_named_entry_code built indexed atAddress
    cases Option.some.inj (atRow.symm.trans atCandidate)
    exact ⟨code, link, names, placed⟩

/-- A local closure reads its translated rows at its linked entry. -/
theorem ext_closure_code {entry : LocalFunEntry} {m id : Nat}
    (built : programExt (funIndex := none) core external = some program)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (resolved : program.funs m id = some entry) :
    ∃ (f : ssa.SsaFunction) (code : ExtFunctionCode program f entry.pc),
      core.functions.val[id]? = some f ∧ f.mod_atom.val = m ∧
      code.link = CoreToFullSsa.programLink (funIndex := none) core ∧ code.names = .ofProgram core ∧
      InstalledCodePlacement core f entry.pc ∧ FactRoot core id := by
  have funs := (CoreToFullSsa.programWith_tables (member := CoreToFullSsa.extMember) built).2.1
  obtain ⟨f, atFunction, named, moduleAt, _, address, creator, belongs, row, atRow, dst, free, declared, _⟩ :=
    closure_declared_of_funs funs resolved
  obtain ⟨found, code, foundAt, _, link, names, placed⟩ := ext_named_entry_code built indexed address
  rw [named] at foundAt
  cases Option.some.inj (foundAt.symm.trans atFunction)
  exact ⟨f, code, atFunction, moduleAt, link, names, placed,
    named ▸ FactRoot.closure belongs atRow declared⟩

/-- An export reads its translated rows at its linked entry. -/
theorem ext_export_code {m n arity pc : Nat} (built : programExt (funIndex := none) core external = some program)
    (closed : FoldExternalEntries core external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (resolved : program.exports m n arity = .function pc) :
    ∃ (id : ssa.FuncId) (f : ssa.SsaFunction) (code : ExtFunctionCode program f pc),
      (CoreToFullSsa.programLink (funIndex := none) core).exportId m n arity = some id ∧
      core.functions.val[id.val]? = some f ∧ f.mod_atom.val = m ∧
      code.link = CoreToFullSsa.programLink (funIndex := none) core ∧ code.names = .ofProgram core ∧
      InstalledCodePlacement core f pc ∧ FactRoot core id.val := by
  have table := (CoreToFullSsa.programWith_tables (member := CoreToFullSsa.extMember) built).2.2
  obtain ⟨_, _, _, id, declared, _, _, _, nameAt⟩ := export_declared_of_table table closed resolved
  have exportAt := resolved
  rw [table] at exportAt
  simp only [nameAt] at exportAt
  cases located : findEntry (moduleLayout core m) id with
  | none => simp [located] at exportAt
  | some base =>
    have exactBase := Export.function.inj (by simpa [located] using exportAt)
    subst base
    obtain ⟨f, code, atFunction, moduleAt, link, names, placed⟩ := ext_named_entry_code built indexed located
    exact ⟨id, f, code, nameAt, atFunction, moduleAt, link, names, placed, FactRoot.exported declared⟩

end BeamcProofs.Opt.FullPassSound.Fold
