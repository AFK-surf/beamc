import BeamcProofs.Frontend.DecodeTables

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam

attribute [local step] atom_ref_exact

/-- The ImpT parser reads module and function names through the very same
AtU8 slice. Only those two positions are rebased. -/
theorem import_entry_exact (moduleIndex functionIndex arity : U32) (atoms : Slice String) :
    beam.import_entry (moduleIndex, functionIndex, arity) atoms
      ⦃ (r : core.result.Result ImportEntry CompileError) =>
      ∀ e, r = .Ok e →
        e.mod_atom.val < atoms.length ∧ e.fun_atom.val < atoms.length ∧
        e.mod_atom.val + 1 = moduleIndex.val ∧ e.fun_atom.val + 1 = functionIndex.val ∧
        e.arity = arity ⦄ := by
  unfold beam.import_entry
  step*
  grind

/-- The ExpT entry parser keeps arity and label while rebasing the atom index. -/
theorem export_entry_exact (functionIndex arity label : U32) (atoms : Slice String) :
    beam.export_entry (functionIndex, arity, label) atoms
      ⦃ (r : core.result.Result ExportEntry CompileError) =>
      ∀ e, r = .Ok e → e.fun_atom.val < atoms.length ∧
        e.fun_atom.val + 1 = functionIndex.val ∧ e.arity = arity ∧ e.label = label ⦄ := by
  unfold beam.export_entry
  step*
  grind

/-- FunT stores total arity, including captured slots. Successful parsing
checks both the captured count and the atom position before lowering. -/
theorem fun_entry_bounds (reader : beam.reader.Reader) (atoms : Slice String) :
    beam.read_fun_entry reader atoms
      ⦃ (r : core.result.Result FunEntry CompileError) (_ : beam.reader.Reader) =>
      ∀ f, r = .Ok f → f.fun_atom.val < atoms.length ∧ f.num_free.val ≤ f.arity.val ⦄ := by
  unfold beam.read_fun_entry
  step*
  grind

/-- A code chunk and its Line-table flag select at most one decoded stream
and header. The production slice names this entry point `parse_code`. -/
theorem parse_code_unique (bytes : Slice U8) (hasLine : Bool) {code₁ code₂}
    (h₁ : beam.parse_code bytes hasLine = ok (.Ok code₁))
    (h₂ : beam.parse_code bytes hasLine = ok (.Ok code₂)) : code₁ = code₂ := by
  cases Result.ok_injective (h₁.symm.trans h₂)
  rfl

end BeamcProofs.Frontend
