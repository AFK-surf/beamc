import BeamcProofs.Opt.FullPassSound.Fold.InstalledFacts
import BeamcProofs.Opt.FullPassSound.Fold.CheckedExportEntry

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

open Lean Elab Tactic in
local elab "coreLayout% " helper:ident : term => do
  let decl := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore decl (decl.append helper.getId))

private abbrev moduleLayout := coreLayout% moduleLayout
private abbrev findEntry := coreLayout% findEntry
private abbrev placeFunctions := coreLayout% placeFunctions

def InstalledCodePlacement (core : ssa.SsaProgram) (f : ssa.SsaFunction) (base : Nat) : Prop :=
  (f, base) ∈ moduleLayout core f.mod_atom.val

private theorem placed_base_lower_bound {functions : List ssa.SsaFunction}
    {f : ssa.SsaFunction} {base start : Nat}
    (placed : (f, base) ∈ placeFunctions functions start) : start ≤ base := by
  induction functions generalizing start with
  | nil => cases placed
  | cons first rest ih =>
    change (f, base) ∈ (first, start) :: _ at placed
    rcases List.mem_cons.mp placed with same | later
    · exact (Prod.mk.inj same).2.symm.le
    · have beyond := ih later
      rw [RowCompaction.blockPc_rowOffset] at beyond
      omega

private theorem placed_intervals_agree {functions : List ssa.SsaFunction}
    {f g : ssa.SsaFunction} {base other start pc : Nat}
    (placed : (f, base) ∈ placeFunctions functions start)
    (compared : (g, other) ∈ placeFunctions functions start)
    (inside : base ≤ pc ∧ pc < CoreToFullSsa.blockPc f base f.blocks.val.length)
    (alsoInside : other ≤ pc ∧ pc < CoreToFullSsa.blockPc g other g.blocks.val.length) :
    f = g ∧ base = other := by
  induction functions generalizing start with
  | nil => cases placed
  | cons first rest ih =>
    change (f, base) ∈ (first, start) :: _ at placed
    change (g, other) ∈ (first, start) :: _ at compared
    rcases List.mem_cons.mp placed with same | later
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      rcases List.mem_cons.mp compared with equal | later
      · exact ⟨(Prod.mk.inj equal).1.symm, (Prod.mk.inj equal).2.symm⟩
      · have beyond := placed_base_lower_bound later
        omega
    · rcases List.mem_cons.mp compared with equal | farther
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
        have beyond := placed_base_lower_bound later
        omega
      · exact ih later farther

theorem InstalledCodePlacement.unique_at_pc {core : ssa.SsaProgram}
    {f g : ssa.SsaFunction} {base other pc : Nat}
    (placed : InstalledCodePlacement core f base)
    (compared : InstalledCodePlacement core g other)
    (modEq : f.mod_atom.val = g.mod_atom.val)
    (inside : base ≤ pc ∧ pc < CoreToFullSsa.blockPc f base f.blocks.val.length)
    (alsoInside : other ≤ pc ∧ pc < CoreToFullSsa.blockPc g other g.blocks.val.length) :
    f = g ∧ base = other := by
  unfold InstalledCodePlacement at placed compared
  rw [← modEq] at compared
  exact placed_intervals_agree placed compared inside alsoInside

private theorem placed_function_member {functions : List ssa.SsaFunction}
    {f : ssa.SsaFunction} {pc start : Nat}
    (placed : (f, pc) ∈ placeFunctions functions start) : f ∈ functions := by
  induction functions generalizing start with
  | nil => cases placed
  | cons first rest ih =>
    change (f, pc) ∈ (first, start) :: _ at placed
    rcases List.mem_cons.mp placed with equal | later
    · cases Prod.mk.inj equal |>.1
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih later)

private theorem found_entry_name {layout : List (ssa.SsaFunction × Nat)}
    {id : ssa.FuncId} {pc : Nat} (found : findEntry layout id = some pc) :
    ∃ f, (f, pc) ∈ layout ∧ f.id.val = id.val := by
  change (layout.findSome? fun (f, base) => if f.id.val = id.val then some base else none) = some pc at found
  obtain ⟨prefixRows, ⟨f, base⟩, suffixRows, layoutEq, exactEntry, _⟩ :=
    List.findSome?_eq_some_iff.mp found
  dsimp only at exactEntry
  split at exactEntry
  · rename_i idEq
    cases Option.some.inj exactEntry
    exact ⟨f, layoutEq.symm ▸ List.mem_append_right prefixRows List.mem_cons_self, idEq⟩
  · cases exactEntry

/-- A layout entry found by function id is that function's placement. -/
theorem named_entry_placement {core : ssa.SsaProgram} {id : ssa.FuncId} {m pc : Nat}
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (found : findEntry (moduleLayout core m) id = some pc) :
    ∃ f : ssa.SsaFunction, core.functions.val[id.val]? = some f ∧ f.mod_atom.val = m ∧
      InstalledCodePlacement core f pc := by
  obtain ⟨f, placed, named⟩ := found_entry_name found
  have source := List.mem_filter.mp (placed_function_member placed)
  have moduleAt := beq_iff_eq.mp source.2
  obtain ⟨offset, atFunction⟩ := List.mem_iff_getElem?.mp source.1
  have sameIndex : offset = id.val := (indexed atFunction).symm.trans named
  subst offset
  refine ⟨f, atFunction, moduleAt, ?_⟩
  unfold InstalledCodePlacement
  rw [moduleAt]
  exact placed

private theorem fold_named_entry_code
    {core : ssa.SsaProgram} {external : Exports} {program : Program}
    {id : ssa.FuncId} {m pc : Nat} (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (found : findEntry (moduleLayout core m) id = some pc) :
    ∃ (f : ssa.SsaFunction) (code : ReferenceFunctionCode program f pc),
      core.functions.val[id.val]? = some f ∧ f.mod_atom.val = m ∧
      code.resolve = (fun _ => none) ∧ code.link = CoreToFullSsa.programLink (funIndex := none) core ∧ InstalledCodePlacement core f pc := by
  obtain ⟨f, atFunction, moduleAt, placed⟩ := named_entry_placement indexed found
  obtain ⟨code, resolver, link⟩ := linked_reference_function_at built
    (List.mem_of_getElem? atFunction) placed
  exact ⟨f, code, atFunction, moduleAt, resolver, link, placed⟩

theorem fold_direct_code
    {core : ssa.SsaProgram} {external : Exports} {program : Program}
    {id : ssa.FuncId} {f : ssa.SsaFunction} {pc : Nat}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (found : (CoreToFullSsa.programLink (funIndex := none) core).callee id = some (f, pc)) :
    ∃ code : ReferenceFunctionCode program f pc,
      code.resolve = (fun _ => none) ∧ code.link = CoreToFullSsa.programLink (funIndex := none) core ∧ InstalledCodePlacement core f pc := by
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
    obtain ⟨named, code, atRow, _, resolver, link, placed⟩ := fold_named_entry_code built indexed atAddress
    cases Option.some.inj (atRow.symm.trans atCandidate)
    exact ⟨code, resolver, link, placed⟩

theorem fold_closure_code
    {core : ssa.SsaProgram} {external : Exports} {program : Program}
    {entry : LocalFunEntry} {m id : Nat}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (resolved : program.funs m id = some entry) :
    ∃ (f : ssa.SsaFunction) (code : ReferenceFunctionCode program f entry.pc),
      core.functions.val[id]? = some f ∧ f.mod_atom.val = m ∧
      code.resolve = (fun _ => none) ∧ code.link = CoreToFullSsa.programLink (funIndex := none) core ∧ InstalledCodePlacement core f entry.pc ∧ FactRoot core id := by
  obtain ⟨f, atFunction, named, moduleAt, _, address, creator, belongs, row, atRow, dst, free, declared, _⟩ :=
    fold_linked_closure_declared built resolved
  obtain ⟨found, code, foundAt, _, resolver, link, placed⟩ := fold_named_entry_code built indexed address
  rw [named] at foundAt
  cases Option.some.inj (foundAt.symm.trans atFunction)
  exact ⟨f, code, atFunction, moduleAt, resolver, link, placed,
    named ▸ FactRoot.closure belongs atRow declared⟩

/-- A compiled export lookup supplies the exact function-table row and
its reference code. The fact checker indexes the same declared function. -/
theorem fold_export_code {core : ssa.SsaProgram} {external : Exports} {program : Program}
    {m n arity pc : Nat} (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : FoldExternalEntries core external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (resolved : program.exports m n arity = .function pc) :
    ∃ (id : ssa.FuncId) (f : ssa.SsaFunction) (code : ReferenceFunctionCode program f pc),
      (CoreToFullSsa.programLink (funIndex := none) core).exportId m n arity = some id ∧
      core.functions.val[id.val]? = some f ∧ f.mod_atom.val = m ∧
      code.resolve = (fun _ => none) ∧ code.link = CoreToFullSsa.programLink (funIndex := none) core ∧ InstalledCodePlacement core f pc ∧ FactRoot core id.val := by
  obtain ⟨_, _, _, id, declared, _, _, _, nameAt⟩ := fold_linked_export_declared built closed resolved
  have exportAt := resolved
  rw [reference_export_table built] at exportAt
  simp only [nameAt] at exportAt
  cases located : findEntry (moduleLayout core m) id with
  | none => simp [located] at exportAt
  | some base =>
    have exactBase := Export.function.inj (by simpa [located] using exportAt)
    subst base
    obtain ⟨f, code, atFunction, moduleAt, resolver, link, placed⟩ := fold_named_entry_code built indexed located
    exact ⟨id, f, code, nameAt, atFunction, moduleAt, resolver, link, placed, FactRoot.exported declared⟩

/-- The entry-slot widths enforced by the CoreSSA verifier and by the
BEAM export-table validation before lifting. -/
structure FoldEntryShapes (core : ssa.SsaProgram) : Prop where
  parameters : ∀ {index : Nat} {f : ssa.SsaFunction} {entry : ssa.SsaBlock},
    core.functions.val[index]? = some f → f.blocks.val.head? = some entry →
    entry.params.val.length = f.param_types.val.length
  exports : ∀ {m n a : U32} {id : ssa.FuncId} {f : ssa.SsaFunction},
    (m, n, a, id) ∈ core.exports.val → core.functions.val[id.val]? = some f →
    a.val = f.param_types.val.length

theorem FoldEntryShapes.export_width
    {core : ssa.SsaProgram} {program : Program} {f : ssa.SsaFunction}
    {m n a pc : Nat} {id : ssa.FuncId} {code : ReferenceFunctionCode program f pc}
    (shapes : FoldEntryShapes core)
    (named : (CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id)
    (located : core.functions.val[id.val]? = some f) :
    a = code.entry.params.val.length := by
  rw [CoreToFullSsa.programLink_exportId] at named
  obtain ⟨prior, declaration, later, contents, selected, _⟩ := List.findSome?_eq_some_iff.mp named
  rcases declaration with ⟨moduleName, functionName, arity, entry⟩
  dsimp only at selected
  split at selected
  · rename_i agrees
    cases Option.some.inj selected
    have member : (moduleName, functionName, arity, id) ∈ core.exports.val :=
      contents.symm ▸ List.mem_append_right prior List.mem_cons_self
    exact agrees.2.2.symm.trans ((shapes.exports member located).trans
      (shapes.parameters located code.entryRead).symm)
  · cases selected

/-- A declared export seeds only its parameter slots, so initial facts are
valid at the exact reachable entry without a separate runtime premise. -/
theorem installed_export_root {core : ssa.SsaProgram} {external : Exports}
    {program : Program} {facts : opt.facts.Facts} {call : ExportedCall}
    {process : Process World} {point : Point}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : FoldExternalEntries core external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (installed : StableInstalledFacts core facts)
    (entered : call.entry program = some point) :
    ∃ (id : ssa.FuncId) (f : ssa.SsaFunction) (code : ReferenceFunctionCode program f point.pc)
      (table : alloc.vec.Vec witness.ValFact), core.functions.val[id.val]? = some f ∧
      facts.vals.val[id.val]? = some table ∧ f.mod_atom.val = point.modAtom ∧
      code.resolve = (fun _ => none) ∧ code.link = CoreToFullSsa.programLink (funIndex := none) core ∧ InstalledCodePlacement core f point.pc ∧
      FactLive core facts id.val ∧
      (CoreToFullSsa.programLink (funIndex := none) core).exportId call.modAtom call.funAtom call.args.length = some id ∧
      ScopedFacts code table.deref point.pc (State.initial point process call.args).frame.regs := by
  have lookup := entered
  unfold ExportedCall.entry at lookup
  split at lookup
  swap
  · cases lookup
  cases resolved : program.exports call.modAtom call.funAtom call.args.length <;> rw [resolved] at lookup
  all_goals try solve | cases lookup
  case function pc =>
    cases Option.some.inj lookup
    obtain ⟨id, f, code, nameAt, atFunction, moduleAt, resolver, link, placed, root⟩ :=
      fold_export_code built closed indexed resolved
    obtain ⟨table, tableAt, _⟩ := installed.rows atFunction
    have entryPoint : call.entry program = some ⟨f.mod_atom.val, pc⟩ := by
      simpa only [moduleAt] using entered
    have seedFacts : ScopedFacts code table.deref pc
        (State.initial ⟨f.mod_atom.val, pc⟩ process call.args).frame.regs :=
      fun {_ _} => ScopedFacts.enter_exported_root built closed installed.exports
        entryPoint nameAt atFunction tableAt
    refine ⟨id, f, code, table, atFunction, tableAt, moduleAt, resolver, link, placed,
      .root (List.getElem?_eq_some_iff.mp atFunction).1 root, nameAt, ?_⟩
    exact fun {_ _} => seedFacts

end BeamcProofs.Opt.FullPassSound.Fold
