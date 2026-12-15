/-
`IMAGE-DATA` (`Image.funs`, V5; F-A #1451): the object's local fun signature table is the one the
certified build's `finish_checked` checked. In the certified (narrow) build the selected program has
no `MakeFun` (`finish_checked_no_closures_certified`), so the linked local fun rows give no closure
and `Image.ofProgram`'s table is empty; a booted call's arguments, valid for that table
(`ExportBoot.entered_valid`, the loader booting with the object's own table, `META-LOAD`), are valid
for any program (`validEntryValue_of_none`).
-/
import BeamcProofs.Top.OrchLocalFuns
import BeamcProofs.Top.Boot

namespace BeamcProofs.Top.ImageFuns

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine BeamcProofs.Top
open BeamcProofs.Sim
open BeamcProofs.Opt.FullPassSound (ExportedCall)

/-- A value valid for the empty signature table (no local closure) is valid for every table. -/
theorem validEntryValue_of_none {funs : FunSignatures} {v : FullVal}
    (h : ValidEntryValue (fun _ _ => none) v) : ValidEntryValue funs v := by
  induction h with
  | int n => exact .int n
  | floatBits b => exact .floatBits b
  | atom i => exact .atom i
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | tuple _ ih => exact .tuple ih
  | bitstring s => exact .bitstring s
  | map _ _ ih1 ih2 => exact .map ih1 ih2
  | localFun hf _ _ => exact absurd hf (by simp)
  | exportedFun m f a => exact .exportedFun m f a
  | record _ ih => exact .record ih
  | pid i => exact .pid i
  | port i => exact .port i
  | ref i => exact .ref i

/-- **The certified build's image has no local closure** (`IMAGE-DATA` on the narrow scope): the
local fun rows `finish_checked` linked are exactly the selected program's closures, and the
certified build accepts none. -/
theorem programFuns_certified {E : Type} {ends : BeamcCore.Orch.PipelineEnds E} {e0 e1 : E}
    {m : BeamcCore.Mach.mach.PhysMachProgram} {target : BeamcCore.Opt.Target}
    {out : BeamcCore.Verify.encode.CompiledProgram}
    (h : BeamcCore.Orch.finish_checked ends e0 m target true = ok (.Ok out, e1)) :
    programFuns out = fun _ _ => none := by
  obtain ⟨tail, first, rows, hrows, _, hiff, hno⟩ :=
    Orch.LocalFuns.finish_checked_localFunRows ends e0 e1 m target true out h
  have hrows' : localFunRows out = some (rowsOf tail.val first.val rows.val) := hrows rowsOf
  funext mod fid
  unfold programFuns
  rw [hrows']
  cases ht : tailFuns out.funcs.val (rowsOf tail.val first.val rows.val) mod fid with
  | none => simp [ht]
  | some n => exact absurd ((hiff rfl mod fid n).1 ht) (hno rfl mod fid n)

/-- **The certified build's image has no closure identity** (FUNINDEX-OF-IMAGE on the narrow
scope): every row `programFunIndex` could read is a local fun row at a function's x-entry, which
would give that function a closure (`tailFuns`, the same rows read for their free counts), and the
certified build accepts none. -/
theorem programFunIndex_certified {E : Type} {ends : BeamcCore.Orch.PipelineEnds E} {e0 e1 : E}
    {m : BeamcCore.Mach.mach.PhysMachProgram} {target : BeamcCore.Opt.Target}
    {out : BeamcCore.Verify.encode.CompiledProgram}
    (h : BeamcCore.Orch.finish_checked ends e0 m target true = ok (.Ok out, e1)) :
    ∀ g, programFunIndex out g = none := by
  obtain ⟨tail, first, rows, hrows, _, hiff, hno⟩ :=
    Orch.LocalFuns.finish_checked_localFunRows ends e0 e1 m target true out h
  intro g
  unfold programFunIndex
  rw [hrows indexRowsOf]
  cases hcf : out.funcs.val[g]? with
  | none => simp
  | some cf =>
    by_cases hx : cf.xentry.val = 0
    · simp [hx]
    · cases hk : (List.range rows.val).find?
          (fun k => rdv tail.val (first.val + 28 * k) == cf.xentry.val) with
      | none =>
        simp [hx, indexRowsOf, List.find?_map, Function.comp_def, hk]
      | some k =>
        exfalso
        have ht : tailFuns out.funcs.val (rowsOf tail.val first.val rows.val)
            (rdv tail.val (first.val + 28 * k + 8)) g =
            some (rdv tail.val (first.val + 28 * k + 4)) := by
          simp [tailFuns, hcf, hx, rowsOf, List.find?_map, Function.comp_def, hk]
        exact hno rfl _ g _ ((hiff rfl _ g _).1 ht)

/-- A booted call of a model that boots with the object's table `obj.funs`, where that table is
empty, is valid for every program. -/
theorem boot_valid {St World : Type} {model : NativeModel St World} {pc : St → Nat}
    {ret : St → BitVec 64} {bootRet : BitVec 64} {isa : Nat → List FullVal → Process World → St → Prop}
    {textLength : Nat} {obj : Image} (empty : obj.funs = fun _ _ => none)
    (booting : model.BootsAtExports pc ret obj.funs bootRet isa textLength)
    {call : ExportedCall} {process : Process World} {native}
    (booted : model.boot obj call process native) (funs : FunSignatures) :
    ∀ v ∈ call.args, ValidEntryValue funs v := by
  obtain ⟨⟨b, hb⟩, _⟩ := booting
  rw [hb] at booted
  obtain ⟨_, _, entered, _⟩ := booted
  intro v hv
  have valid := b.entered_valid entered v hv
  rw [empty] at valid
  exact validEntryValue_of_none valid

end BeamcProofs.Top.ImageFuns
