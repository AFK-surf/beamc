import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Opt.FullPassSound.Layout

namespace BeamcProofs.Opt.FullPassSound

open BeamcCore.Opt
open Spec FullMachine

local elab "referenceHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private abbrev moduleLayout := referenceHelper% moduleLayout
private abbrev findEntry := referenceHelper% findEntry

/-- The capture clauses in the exact order used by the reference linker. -/
abbrev referenceCaptureCounts := referenceHelper% captureCounts

/-- The fields consulted by the reference direct-call and closure resolvers. -/
structure SameFunctionHeader (source target : ssa.SsaFunction) : Prop where
  id : target.id = source.id
  modAtom : target.mod_atom = source.mod_atom
  funAtom : target.fun_atom = source.fun_atom
  conv : target.conv = source.conv
  params : target.param_types = source.param_types
  results : target.ret_types = source.ret_types

theorem SameFunctionHeader.refl (f : ssa.SsaFunction) : SameFunctionHeader f f :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem bind_some_option (value : α) (next : α → Option β) :
    (do let input ← some value; next input : Option β) = next value := rfl

/-- The linker's closure table depends on the first capture count for each
boxed function at its real function-table index. -/
theorem reference_closures_of_preserved_counts {source target : ssa.SsaProgram}
    (layout : PcLayout)
    (paired : ∀ (index : Nat) f, source.functions.val[index]? = some f →
      ∃ g, target.functions.val[index]? = some g ∧ SameFunctionHeader f g)
    (missing : ∀ (index : Nat), source.functions.val[index]? = none → target.functions.val[index]? = none)
    (placed : ∀ modAtom id, findEntry (moduleLayout target modAtom) id =
      (findEntry (moduleLayout source modAtom) id).map (layout modAtom))
    (counts : ∀ (index : Nat) f, source.functions.val[index]? = some f → f.id.val = index →
      f.conv = .Boxed →
      (referenceCaptureCounts target).lookup index = (referenceCaptureCounts source).lookup index) :
    (Extracted.CoreToFullSsa.programLink (funIndex := none) target).funs =
      layout.closures (Extracted.CoreToFullSsa.programLink (funIndex := none) source).funs := by
  funext modAtom index
  -- Without the FunT index table both closure tables are empty (fail-closed, `FUNINDEX-TOP`).
  rfl

/-- Linked call sites agree on the callee ABI and relocate each address in
its own module's code space. -/
inductive LinkedCallee (layout : PcLayout) :
    Option (ssa.SsaFunction × Nat) → Option (ssa.SsaFunction × Nat) → Prop where
  | absent : LinkedCallee layout none none
  | present {original target : ssa.SsaFunction} {before after : Nat}
      (modAtom : target.mod_atom = original.mod_atom)
      (funAtom : target.fun_atom = original.fun_atom)
      (conv : target.conv = original.conv)
      (params : target.param_types = original.param_types)
      (results : target.ret_types = original.ret_types)
      (entry : after = layout original.mod_atom.val before) :
      LinkedCallee layout (some (original, before)) (some (target, after))

end BeamcProofs.Opt.FullPassSound
