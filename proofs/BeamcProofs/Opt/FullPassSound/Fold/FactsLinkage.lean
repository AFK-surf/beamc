import BeamcProofs.Opt.FullPassSound.Gvn.ModuleLayout

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open Extracted.CoreToFullSsa.Internal (findEntry moduleLayout)

/-- The loader may resolve builtins, and its function bindings refer only to
declared CoreSSA exports with the same MFA and function entry. This is the
export table whose entries the facts checker treats as address-taken. -/
def FoldExternalEntries (core : ssa.SsaProgram) (external : Exports) : Prop :=
  ∀ m n a pc, external m n a = .function pc →
    ∃ id f, (CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id ∧
      (CoreToFullSsa.programLink (funIndex := none) core).callee id = some (f, pc) ∧ f.mod_atom.val = m

theorem FoldExternalEntries.of_builtin_or_missing {core : ssa.SsaProgram} {external : Exports}
    (builtinOrMissing : ∀ m n a, external m n a = .builtin ∨ external m n a = .undefined) :
    FoldExternalEntries core external := by
  intro m n a pc found
  rcases builtinOrMissing m n a with h | h <;> rw [h] at found <;> cases found

/-- Every reference export that can enter a function has a declaration
consulted by the production facts checker. -/
theorem export_declared_of_table {core : ssa.SsaProgram} {external : Exports}
    {source : Program}
    (table : source.exports = fun modAtom funAtom arity =>
      match (CoreToFullSsa.programLink (funIndex := none) core).exportId modAtom funAtom arity with
      | some idFn => ((findEntry (moduleLayout core modAtom) idFn).map Export.function).getD .undefined
      | none => external modAtom funAtom arity)
    (entries : FoldExternalEntries core external)
    {m n a pc : Nat} (found : source.exports m n a = .function pc) :
    ∃ (modAtom funAtom : U32) (arity : U32) (id : ssa.FuncId),
      (modAtom, funAtom, arity, id) ∈ core.exports.val ∧
      modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a ∧
      (CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id := by
  rw [table] at found
  cases located : (CoreToFullSsa.programLink (funIndex := none) core).exportId m n a with
  | none =>
    simp only [located] at found
    obtain ⟨id, _, declared, _, _⟩ := entries m n a pc found
    rw [located] at declared
    cases declared
  | some id =>
    have declared := located
    rw [CoreToFullSsa.programLink_exportId] at declared
    obtain ⟨prior, declaration, later, contents, chosen, _⟩ := List.findSome?_eq_some_iff.mp declared
    rcases declaration with ⟨modAtom, funAtom, arity, entry⟩
    dsimp only at chosen
    split at chosen
    · rename_i same
      cases Option.some.inj chosen
      exact ⟨modAtom, funAtom, arity, id, contents.symm ▸ List.mem_append_right prior List.mem_cons_self,
        same.1, same.2.1, same.2.2, rfl⟩
    · cases chosen

theorem fold_linked_export_declared {core : ssa.SsaProgram} {external : Exports}
    {source : Program} (translated : CoreToFullSsa.program (funIndex := none) core external = some source)
    (entries : FoldExternalEntries core external)
    {m n a pc : Nat} (found : source.exports m n a = .function pc) :
    ∃ (modAtom funAtom : U32) (arity : U32) (id : ssa.FuncId),
      (modAtom, funAtom, arity, id) ∈ core.exports.val ∧
      modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a ∧
      (CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id :=
  export_declared_of_table (reference_export_table translated) entries found

end BeamcProofs.Opt.FullPassSound.Fold
