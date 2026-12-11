/-
F0 row 11 (`entries` OPT-ENTRY) on the F0 sample, in the type of the field of `f0_end_to_end`
(R15), with `linkedStart := LiftWitness.f0LinkedStart`.

A booted call is one of the three exports (`BootWitness.entries_only`, from the loaded export
table), and its arguments are values of the program (`BootsAtExports.boot_valid`, the trusted
`ExportBoot.entered_valid`), checked against `funSignatures LinksWitness.f0Input.funs` as
`f0_end_to_end`'s `booting` states it: that is `call.ValidFor LinksWitness.f0Input`. Valid entry
values are terms (`CallRep.accepts .term`), so `LiftWitness.f0_entries` gives the field.

`f0_entries_at` states the field on `LinkAny.f0InputAt model.link`, as `f0_end_to_end` does once
its link premise is `linkTable` (#1197): `f0InputAt L` and `f0Input = f0InputAt f0Link` differ only
in the imports, which fill names the program does not export and never with a function
(`entry_at`, by `BootEntry.programExt_exports_congr` / `programExt_exports_none`), and have the same
`funs` (`funs_at`), the only part of the program `ValidFor` reads (`validFor_at`).
-/
import BeamcProofs.Top.F0.BootWitness
import BeamcProofs.Top.F0.LiftWitness
import BeamcProofs.Top.F0.LinkAny
import BeamcProofs.Top.F0.BootEntry

namespace BeamcProofs.Top.F0.EntriesWitness

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Top

/-- A valid entry value is a term. -/
theorem validEntry_term {funs : FunSignatures} {v : FullVal} (h : ValidEntryValue funs v) :
    CallRep.accepts .term v = true := by
  cases h <;> rfl

/-- **The `entries` field of `f0_end_to_end`, in its type** (R15), with
`linkedStart := LiftWitness.f0LinkedStart`, from `booting` as `f0_end_to_end` states it. -/
theorem f0_entries {St World : Type} {pc : St → Nat} {ret : St → BitVec 64} {bootRet : BitVec 64}
    {textLength : Nat} (model : NativeModel St World) {obj img : Image}
    (booting : model.BootsAtExports pc ret (funSignatures LinksWitness.f0Input.funs) bootRet textLength)
    (agrees : DriverAgrees obj img)
    (image : img = Image.ofCompiled CompiledData.tablesF0) :
    ∀ call process native, model.boot obj call process native →
      ∃ s, call.ValidFor LinksWitness.f0Input ∧ call.entry LinksWitness.f0Input = some s ∧
        LiftWitness.f0LinkedStart call process = State.initial s process call.args := by
  intro call process native booted
  have valid : call.ValidFor LinksWitness.f0Input := booting.boot_valid booted
  obtain ⟨⟨b, hb⟩, _⟩ := booting
  rw [hb] at booted
  obtain ⟨entry, found, _⟩ := ExportBoot.boot_entry booted
  have exported : (call.modAtom, call.funAtom, call.args.length) = (31, 32, 0) ∨
      (call.modAtom, call.funAtom, call.args.length) = (31, 33, 0) ∨
      (call.modAtom, call.funAtom, call.args.length) = (31, 33, 1) := by
    rcases BootWitness.entries_only agrees image _ _ _ entry found with
      ⟨hm, hf, ha⟩ | ⟨hm, hf, ha⟩ | ⟨hm, hf, ha⟩ <;> simp [hm, hf, ha]
  have terms : call.args.all (CallRep.accepts .term) = true :=
    List.all_eq_true.mpr fun v mem => validEntry_term (valid v mem)
  exact LiftWitness.f0_entries call process exported terms valid

open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt programLink) in
/-- The entry of a call in the run's input program does not depend on the imports. -/
theorem entry_at (L L' : Frontend.Linkage) (call : ExportedCall) :
    call.entry (LinkAny.f0InputAt L) = call.entry (LinkAny.f0InputAt L') := by
  unfold ExportedCall.entry
  split
  · cases found : (programLink RunData.stF0.core).exportId call.modAtom call.funAtom
        call.args.length with
    | none =>
      rw [BootEntry.programExt_exports_none (LinkAny.f0_inputLinks_at L) found,
        BootEntry.programExt_exports_none (LinkAny.f0_inputLinks_at L') found]
      simp only [linkExternal]
      cases L.builtin call.modAtom call.funAtom call.args.length <;>
        cases L'.builtin call.modAtom call.funAtom call.args.length <;> rfl
    | some id =>
      rw [BootEntry.programExt_exports_congr (LinkAny.f0_inputLinks_at L)
        (LinkAny.f0_inputLinks_at L') found]
  · rfl

open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt) in
/-- The run's input program has the same function signatures whatever the imports. -/
theorem funs_at (L L' : Frontend.Linkage) :
    (LinkAny.f0InputAt L).funs = (LinkAny.f0InputAt L').funs := by
  have h := LinkAny.f0_inputLinks_at L
  have h' := LinkAny.f0_inputLinks_at L'
  unfold programExt at h h'
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h h'
  obtain ⟨_, _, e⟩ := h
  obtain ⟨_, _, e'⟩ := h'
  rw [← e, ← e']

/-- `ValidFor` reads only `funs`. -/
theorem validFor_at (L L' : Frontend.Linkage) (call : ExportedCall) :
    call.ValidFor (LinkAny.f0InputAt L) ↔ call.ValidFor (LinkAny.f0InputAt L') := by
  unfold ExportedCall.ValidFor
  rw [funs_at L L']

/-- **The `entries` field of `f0_end_to_end` on `f0InputAt model.link`, in its type** (#1197), with
`linkedStart := LiftWitness.f0LinkedStart`, from `f0_entries` on `f0Input = f0InputAt f0Link`. -/
theorem f0_entries_at {St World : Type} {pc : St → Nat} {ret : St → BitVec 64} {bootRet : BitVec 64}
    {textLength : Nat} (model : NativeModel St World) {obj img : Image}
    (booting : model.BootsAtExports pc ret (funSignatures LinksWitness.f0Input.funs) bootRet textLength)
    (agrees : DriverAgrees obj img)
    (image : img = Image.ofCompiled CompiledData.tablesF0) :
    ∀ call process native, model.boot obj call process native →
      ∃ s, call.ValidFor (LinkAny.f0InputAt model.link) ∧
        call.entry (LinkAny.f0InputAt model.link) = some s ∧
        LiftWitness.f0LinkedStart call process = State.initial s process call.args := by
  intro call process native booted
  obtain ⟨s, valid, entered, start⟩ := f0_entries model booting agrees image call process native booted
  refine ⟨s, (validFor_at model.link RunData.f0Link call).mpr valid, ?_, start⟩
  rw [entry_at model.link RunData.f0Link]
  exact entered

end BeamcProofs.Top.F0.EntriesWitness
