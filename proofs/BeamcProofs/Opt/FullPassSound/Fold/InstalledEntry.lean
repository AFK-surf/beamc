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

/-- A compiled export lookup supplies the exact function-table row and
its reference code. The fact checker indexes the same declared function. -/
theorem fold_export_code {core : ssa.SsaProgram} {external : Exports} {program : Program}
    {m n arity pc : Nat} (built : CoreToFullSsa.program core external = some program)
    (closed : FoldExternalEntries core external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (resolved : program.exports m n arity = .function pc) :
    ∃ (id : ssa.FuncId) (f : ssa.SsaFunction) (code : ReferenceFunctionCode program f pc),
      (CoreToFullSsa.programLink core).exportId m n arity = some id ∧
      core.functions.val[id.val]? = some f ∧ f.mod_atom.val = m ∧
      code.resolve = (fun _ => none) ∧ code.link = CoreToFullSsa.programLink core ∧ FactRoot core id.val := by
  obtain ⟨_, _, _, id, declared, _, _, _, nameAt⟩ := fold_linked_export_declared built closed resolved
  have exportAt := resolved
  rw [reference_export_table built] at exportAt
  simp only [nameAt] at exportAt
  cases located : findEntry (moduleLayout core m) id with
  | none => simp [located] at exportAt
  | some base =>
    have exactBase := Export.function.inj (by simpa [located] using exportAt)
    subst base
    obtain ⟨f, placed, named⟩ := found_entry_name located
    have source := List.mem_filter.mp (placed_function_member placed)
    have moduleAt := beq_iff_eq.mp source.2
    obtain ⟨offset, atFunction⟩ := List.mem_iff_getElem?.mp source.1
    have sameIndex : offset = id.val := (indexed atFunction).symm.trans named
    subst offset
    obtain ⟨code, resolver, link⟩ := linked_reference_function_at built source.1 (moduleAt.symm ▸ placed)
    exact ⟨id, f, code, nameAt, atFunction, moduleAt, resolver, link, FactRoot.exported declared⟩

/-- A declared export seeds only its parameter slots, so initial facts are
valid at the exact reachable entry without a separate runtime premise. -/
theorem installed_export_root {core : ssa.SsaProgram} {external : Exports}
    {program : Program} {facts : opt.facts.Facts} {call : ExportedCall}
    {process : Process World} {point : Point}
    (built : CoreToFullSsa.program core external = some program)
    (closed : FoldExternalEntries core external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (installed : StableInstalledFacts core facts)
    (entered : call.entry program = some point) :
    ∃ (id : ssa.FuncId) (f : ssa.SsaFunction) (code : ReferenceFunctionCode program f point.pc)
      (table : alloc.vec.Vec witness.ValFact), core.functions.val[id.val]? = some f ∧
      facts.vals.val[id.val]? = some table ∧ f.mod_atom.val = point.modAtom ∧
      code.resolve = (fun _ => none) ∧ code.link = CoreToFullSsa.programLink core ∧
      FactLive core facts id.val ∧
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
    obtain ⟨id, f, code, nameAt, atFunction, moduleAt, resolver, link, root⟩ :=
      fold_export_code built closed indexed resolved
    obtain ⟨table, tableAt, _⟩ := installed.rows atFunction
    have entryPoint : call.entry program = some ⟨f.mod_atom.val, pc⟩ := by
      simpa only [moduleAt] using entered
    have seedFacts : ScopedFacts code table.deref pc
        (State.initial ⟨f.mod_atom.val, pc⟩ process call.args).frame.regs :=
      fun {_ _} => ScopedFacts.enter_exported_root built closed installed.exports
        entryPoint nameAt atFunction tableAt
    refine ⟨id, f, code, table, atFunction, tableAt, moduleAt, resolver, link,
      .root (List.getElem?_eq_some_iff.mp atFunction).1 root, ?_⟩
    exact fun {_ _} => seedFacts

end BeamcProofs.Opt.FullPassSound.Fold
