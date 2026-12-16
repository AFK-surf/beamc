/-
`IMAGE-DATA` (`Image.funs`, V5; F-A #1451; IMAGE-FUNS): the object's local fun signature table is the
one `compile_program_with` checked. It is keyed as the runtime names a closure, by module atom and
FunT index (`programFuns`), and every closure it names, the run's full-form translation names with
the same signature (`programFuns_included`): `check_linked_indices` checked each linked row's FunT
index and free count against the FunT (`LinkedRowsChecked`). A booted call's arguments, valid for the
object's table (`ExportBoot.entered_valid`, the loader booting with the object's own table,
`META-LOAD`), are then valid for the translation's (`validEntryValue_mono`).
-/
import BeamcProofs.Top.OrchLocalFuns
import BeamcProofs.Top.Boot
import BeamcProofs.Top.FunIndexDef
import BeamcProofs.Opt.Extracted.CoreToFullSsaExt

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

/-- A signature table `small` included in `big`: every closure `small` names, `big` names with the
same signature. -/
def FunsIncluded (small big : FunSignatures) : Prop :=
  ∀ m index sig, small m index = some sig → big m index = some sig

/-- A value valid for a table is valid for every table that includes it. -/
theorem validEntryValue_mono {small big : FunSignatures} (sub : FunsIncluded small big) {v : FullVal}
    (h : ValidEntryValue small v) : ValidEntryValue big v := by
  induction h with
  | int n => exact .int n
  | floatBits b => exact .floatBits b
  | atom i => exact .atom i
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | tuple _ ih => exact .tuple ih
  | bitstring s => exact .bitstring s
  | map _ _ ih1 ih2 => exact .map ih1 ih2
  | localFun hf _ ih => exact .localFun (sub _ _ _ hf) ih
  | exportedFun m f a => exact .exportedFun m f a
  | record _ ih => exact .record ih
  | pid i => exact .pid i
  | port i => exact .port i
  | ref i => exact .ref i

/-- **`IMAGE-FUNS`**: every closure the certified image's local fun table names (`programFuns`, by
module atom and FunT index), the run's full-form translation names with the same signature. A
linked row's FunT index and free count are the FunT's (`check_linked_indices`, `LinkedRowsChecked`),
its function is the lifted function the FunT entry names, and the translation's closure table
(`closureEntries` under `some st.funIndex`) has that function with that signature. -/
theorem programFuns_included {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (spec : CompileSpec certifiedMode raw target witness extra st)
    {E : Type} {ends : BeamcCore.Orch.PipelineEnds E} {eR e1 : E}
    {out : BeamcCore.Verify.encode.CompiledProgram}
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach target true = ok (.Ok out, e1))
    (linked : LinkedRowsChecked st.beam st.mach out)
    {external : Exports} {input : FullSsa.Program}
    (full : BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt st.core external (some st.funIndex) =
      some input) :
    FunsIncluded (programFuns out) (funSignatures input.funs) := by
  sorry

/-- A booted call of a model that boots with the object's table `obj.funs` is valid for every
table that includes `obj.funs`. -/
theorem boot_valid {St World : Type} {model : NativeModel St World} {pc : St → Nat}
    {ret : St → BitVec 64} {bootRet : BitVec 64} {isa : Nat → List FullVal → Process World → St → Prop}
    {textLength : Nat} {obj : Image} {funs : FunSignatures} (sub : FunsIncluded obj.funs funs)
    (booting : model.BootsAtExports pc ret obj.funs bootRet isa textLength)
    {call : ExportedCall} {process : Process World} {native}
    (booted : model.boot obj call process native) :
    ∀ v ∈ call.args, ValidEntryValue funs v := by
  obtain ⟨⟨b, hb⟩, _⟩ := booting
  rw [hb] at booted
  obtain ⟨_, _, entered, _⟩ := booted
  intro v hv
  exact validEntryValue_mono sub (b.entered_valid entered v hv)

end BeamcProofs.Top.ImageFuns
