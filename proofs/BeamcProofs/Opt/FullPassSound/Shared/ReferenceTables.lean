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
    (Extracted.CoreToFullSsa.programLink target).funs =
      layout.closures (Extracted.CoreToFullSsa.programLink source).funs := by
  funext modAtom index
  let resolve (p : ssa.SsaProgram) (captures : List (Nat × Nat)) (f : ssa.SsaFunction) :
      Option LocalFunEntry := do
    if f.id.val ≠ index ∨ f.mod_atom.val ≠ modAtom then none else
    let n ← captures.lookup index
    if n > f.param_types.val.length then none else
    match f.conv with
    | .UnboxedWorker => none
    | .Boxed => do
      let pc ← findEntry (moduleLayout p modAtom) f.id
      return ⟨pc, ⟨f.param_types.val.length - n, n⟩⟩
  change (do let f ← target.functions.val[index]?; resolve target (referenceCaptureCounts target) f) =
    (do let f ← source.functions.val[index]?; resolve source (referenceCaptureCounts source) f :
      Option LocalFunEntry).map _
  cases found : source.functions.val[index]? with
  | none => rw [missing index found]; rfl
  | some f =>
    obtain ⟨g, edited, header⟩ := paired index f found
    rw [edited]
    change resolve target (referenceCaptureCounts target) g =
      (resolve source (referenceCaptureCounts source) f).map _
    unfold resolve
    rw [header.id, header.modAtom, header.params, header.conv]
    split
    · rfl
    · rename_i valid
      have named : f.id.val = index := by
        by_contra wrong
        exact valid (.inl wrong)
      cases convention : f.conv with
      | Boxed =>
        rw [counts index f found named convention]
        cases (referenceCaptureCounts source).lookup index with
        | none => rfl
        | some count =>
          simp only [bind_some_option]
          split
          · rfl
          · rw [placed modAtom f.id]
            cases findEntry (moduleLayout source modAtom) f.id <;> rfl
      | UnboxedWorker =>
        cases (referenceCaptureCounts target).lookup index <;>
          cases (referenceCaptureCounts source).lookup index <;> simp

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
