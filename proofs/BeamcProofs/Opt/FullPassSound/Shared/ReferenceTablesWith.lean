import BeamcProofs.Opt.FullPassSound.Shared.ReferenceTables

/-! # The closure table under a FunT index table, across a header-preserving edit

`reference_closures_of_preserved_counts` is the case without the table (both closure tables
empty). With the run's FunT index table (`some st.funIndex`, the switch that admits `make_fun3`)
the closure table names real entries; an edit that keeps every function's header and relocates
entry PCs by `layout` relocates the table the same way (`reference_closures_with`). Used by the
lowered chain (`lower_rt`, C2) under the table. -/

namespace BeamcProofs.Opt.FullPassSound

open BeamcCore.Opt
open Spec FullMachine
open Extracted.CoreToFullSsa.Internal (moduleLayout findEntry)

/-- Two function lists paired index by index by a relation that keeps `key` have the same keys. -/
theorem map_eq_of_paired {α β γ : Type} {source : List α} {target : List β} {r : α → β → Prop}
    (key₁ : α → γ) (key₂ : β → γ) (keeps : ∀ a b, r a b → key₂ b = key₁ a)
    (paired : ∀ (index : Nat) a, source[index]? = some a → ∃ b, target[index]? = some b ∧ r a b)
    (missing : ∀ (index : Nat), source[index]? = none → target[index]? = none) :
    target.map key₂ = source.map key₁ := by
  apply List.ext_getElem?
  intro index
  simp only [List.getElem?_map]
  cases hs : source[index]? with
  | none => rw [missing index hs]; rfl
  | some a =>
    obtain ⟨b, hb, rel⟩ := paired index a hs
    rw [hb]
    simp [keeps a b rel]

/-- The function a closure key names reads only each function's module atom and `FuncId`. -/
theorem closureFunction_congr {source target : ssa.SsaProgram}
    (keys : target.functions.val.map (fun f => (f.mod_atom.val, f.id.val)) =
      source.functions.val.map (fun f => (f.mod_atom.val, f.id.val)))
    (funIndex : Option Extracted.CoreToFullSsa.FunIndexTable) (m key : Nat) :
    Extracted.CoreToFullSsa.closureFunction target funIndex m key =
      Extracted.CoreToFullSsa.closureFunction source funIndex m key := by
  cases funIndex with
  | none => rfl
  | some table =>
    have length : target.functions.val.length = source.functions.val.length := by
      simpa using congrArg List.length keys
    have pick : ∀ q : ssa.SsaProgram,
        (q.functions.val.find? fun f => f.mod_atom.val = m ∧ (table m f.id.val).map Prod.fst = some key).map
            (·.id.val) =
          ((q.functions.val.map (fun f => (f.mod_atom.val, f.id.val))).find?
            fun k => k.1 = m ∧ (table m k.2).map Prod.fst = some key).map Prod.snd := by
      intro q
      rw [List.find?_map, Option.map_map]
      rfl
    simp only [Extracted.CoreToFullSsa.closureFunction]
    rw [pick target, pick source, keys, length]

/-- **The closure table under any FunT index table**, after an edit that keeps every function's
header and relocates entry PCs by `layout` (generalizes `reference_closures_of_preserved_counts`,
which is the case `funIndex = none`). -/
theorem reference_closures_with {source target : ssa.SsaProgram}
    (layout : PcLayout)
    (paired : ∀ (index : Nat) f, source.functions.val[index]? = some f →
      ∃ g, target.functions.val[index]? = some g ∧ SameFunctionHeader f g)
    (missing : ∀ (index : Nat), source.functions.val[index]? = none → target.functions.val[index]? = none)
    (placed : ∀ modAtom id, findEntry (moduleLayout target modAtom) id =
      (findEntry (moduleLayout source modAtom) id).map (layout modAtom))
    (funIndex : Option Extracted.CoreToFullSsa.FunIndexTable) :
    (Extracted.CoreToFullSsa.programLink target funIndex).funs =
      layout.closures (Extracted.CoreToFullSsa.programLink source funIndex).funs := by
  funext modAtom key
  have keys := map_eq_of_paired (fun f : ssa.SsaFunction => (f.mod_atom.val, f.id.val))
    (fun f : ssa.SsaFunction => (f.mod_atom.val, f.id.val))
    (fun f g (h : SameFunctionHeader f g) => by rw [h.modAtom, h.id]) paired missing
  simp only [Extracted.CoreToFullSsa.programLink, PcLayout.closures,
    Extracted.CoreToFullSsa.Internal.closureEntries]
  cases funIndex with
  | none => rfl
  | some table =>
    simp only [closureFunction_congr keys]
    generalize Extracted.CoreToFullSsa.closureFunction source (some table) modAtom key = index
    cases hs : source.functions.val[index]? with
    | none => simp [missing index hs]
    | some f =>
      obtain ⟨g, hg, same⟩ := paired index f hs
      simp only [hg, same.id, same.modAtom, same.params, same.conv, Option.bind_eq_bind,
        Option.bind_some]
      split
      · simp
      · cases table modAtom index with
        | none => simp
        | some row =>
          obtain ⟨_, n⟩ := row
          simp only [Option.bind_some]
          split
          · simp
          · cases f.conv with
            | UnboxedWorker => simp
            | Boxed =>
              simp only [placed]
              cases findEntry (moduleLayout source modAtom) f.id <;> simp

end BeamcProofs.Opt.FullPassSound
