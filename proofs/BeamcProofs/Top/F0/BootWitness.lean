/-
F0 rows 5 (`bootExported` BOOT-EXPORT, `exportsEntered` BOOT-ENTRY) on the F0 sample, in the
types of the fields of `f0_end_to_end` (R15), from the source facts of row 4
(`SourceWitness.f0_source`) and the run's export table.

The loaded export table is the encoder's (`DriverAgrees obj img`, its third clause
`obj.entries = img.entries`, from `RunTrace.agrees`), and the encoder's image of the run is
`Image.ofCompiled CompiledData.tablesF0` (`image`, the trace step `--check` compares, `FUNC` rows).
Its export rows are a closed list, so the table is evaluated: entries only for `f0:f/0`,
`f0:module_info/0`, `f0:module_info/1` (atoms `31:32/0`, `31:33/0`, `31:33/1`), and each of the
three has one (`entries_only`, `entries_present`).

What the two fields rest on, besides row 4's hypotheses (`linkTable`, `linkBuiltins`, the trace
step `prepared`): the trace's `image` (checked by `--check`, `FUNC` rows) and the third clause of
its `agrees` (`obj.entries = img.entries`), which nothing checks yet: the written object's export
table is not read back (`objF0.entries` is empty; F0 row 5a, B2). So on today's `objF0` the
premise is false (`¬ DriverAgrees objF0 imgF0`: `imgF0.entries 31 32 0 = some 310`), while in
`f0_end_to_end` `obj` is an open binder and the premise is not instantiated. On an empty table
`bootExported` holds vacuously (nothing boots) and `exportsEntered` is false. R10 for both: not
instantiated, until the export table is read back and `obj.entries = img.entries` is decided.
-/
import BeamcProofs.Top.F0.SourceWitness
import BeamcProofs.Top.Boot
import BeamcProofs.Top.Obligations
import BeamcProofs.Top.F0.CompiledData

namespace BeamcProofs.Top.F0.BootWitness

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Top

/-- The three exports of the F0 sample, as `(module, function, arity)` atoms. -/
def F0Export (m f a : Nat) : Prop :=
  (m = 31 ∧ f = 32 ∧ a = 0) ∨ (m = 31 ∧ f = 33 ∧ a = 0) ∨ (m = 31 ∧ f = 33 ∧ a = 1)

/-- The run's loaded export table has entries only for the three exports. -/
theorem entries_only {obj img : Image} (agrees : DriverAgrees obj img)
    (image : img = Image.ofCompiled CompiledData.tablesF0) :
    ∀ m f a entry, obj.entries m f a = some entry → F0Export m f a := by
  intro m f a entry h
  rw [agrees.2.2.1, image] at h
  have rows : CompiledData.tablesF0.exports = some [(31, 32, 0, 310), (31, 33, 0, 315), (31, 33, 1, 320)] :=
    rfl
  simp only [Image.ofCompiled, rows, Option.getD_some] at h
  obtain ⟨row, found, _⟩ := Option.bind_eq_some_iff.mp h
  have mem := List.mem_of_find?_eq_some found
  have sat := List.find?_some found
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> simp only [Bool.and_eq_true, beq_iff_eq] at sat <;>
    obtain ⟨⟨h1, h2⟩, h3⟩ := sat <;> subst h1 h2 h3 <;> simp [F0Export]

/-- Each of the three exports has an entry in the run's loaded export table. -/
theorem entries_present {obj img : Image} (agrees : DriverAgrees obj img)
    (image : img = Image.ofCompiled CompiledData.tablesF0) :
    ∀ m f a, F0Export m f a → ∃ entry, obj.entries m f a = some entry := by
  intro m f a h
  rw [agrees.2.2.1, image]
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨310, rfl⟩
  · exact ⟨315, rfl⟩
  · exact ⟨320, rfl⟩

/-- The source program of the run, under row 4's hypotheses: it is a canonical renaming of the
projection, with the F0 source facts and the three exports. -/
private theorem source_of {link : Frontend.Linkage}
    (linkTable : link.names = RunData.stF0.core.atom_table.val)
    (linkBuiltins : link.builtin 25 34 1 = true ∧ link.builtin 25 34 2 = true)
    (prepared : BeamcCore.Lift.ssa.program.lift_prepare RunData.stF0.beam =
      ok (.Ok RunData.planF0))
    {source : LiftGuard.SourceProgram} (sourceOf : SourceProgramOf link RunData.stF0.beam source) :
    SourceFacts.F0SourceFacts source ∧
      source.tables.exports 31 32 0 = .function 3 ∧ source.tables.exports 31 33 0 = .function 9 ∧
      source.tables.exports 31 33 1 = .function 15 := by
  obtain ⟨plan, raw, names, prep, proj, rfl⟩ := sourceOf
  obtain ⟨_, _, facts, e⟩ :=
    SourceWitness.f0_source linkTable linkBuiltins prepared plan raw names prep proj
  exact ⟨facts, e⟩

/-- A function the source exports is one of the three. -/
private theorem exported_is_f0 {source : LiftGuard.SourceProgram}
    (facts : SourceFacts.F0SourceFacts source) {m f a pc : Nat}
    (h : source.tables.exports m f a = .function pc) : F0Export m f a := by
  obtain ⟨rfl, arity⟩ := facts.shape.entry m f a pc h
  rcases facts.exportsAgree f a pc h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases arity with ⟨rfl, _⟩ | ⟨_, h9⟩ | ⟨_, h15⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · cases h9
    · cases h15
  · rcases arity with ⟨_, h3⟩ | ⟨rfl, _⟩ | ⟨_, h15⟩
    · cases h3
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · cases h15
  · rcases arity with ⟨_, h3⟩ | ⟨_, h9⟩ | ⟨rfl, _⟩
    · cases h3
    · cases h9
    · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

/-- **The `bootExported` field of `f0_end_to_end`, in its type** (R15), from what it uses of the
boot premise: a process the model starts is at an entry of the loaded export table (`bootEntry`),
so it is a call of one of the three exports (`entries_only`), which the source exports (row 4),
and the source boots there too. `f0_bootExported` gives `bootEntry` from today's
`BootsAtExports`; after #1200 (`BootsAtExports pc ret funs bootRet textLength`, a conjunction) it
is `fun _ _ _ booted => by obtain ⟨⟨b, eq⟩, _⟩ := booting; rw [eq] at booted;
exact (ExportBoot.boot_entry booted).imp fun _ h => h.1`. -/
theorem f0_bootExported_of {St World : Type} (model : NativeModel St World)
    {obj : Image}
    (linkTable : model.link.names = RunData.stF0.core.atom_table.val)
    (linkBuiltins : model.link.builtin 25 34 1 = true ∧ model.link.builtin 25 34 2 = true)
    (prepared : BeamcCore.Lift.ssa.program.lift_prepare RunData.stF0.beam =
      ok (.Ok RunData.planF0))
    (bootEntry : ∀ call process native, model.boot obj call process native →
      ∃ entry, obj.entries call.modAtom call.funAtom call.args.length = some entry)
    {img : Image} (agrees : DriverAgrees obj img)
    (image : img = Image.ofCompiled CompiledData.tablesF0) :
    ∀ source, SourceProgramOf model.link RunData.stF0.beam source →
      ∀ call process native, model.boot obj call process native →
        ∃ start, SourceBoot source call process start := by
  intro source sourceOf call process native booted
  obtain ⟨_, e1, e2, e3⟩ := source_of linkTable linkBuiltins prepared sourceOf
  obtain ⟨entry, found⟩ := bootEntry call process native booted
  rcases entries_only agrees image _ _ _ entry found with ⟨hm, hf, ha⟩ | ⟨hm, hf, ha⟩ | ⟨hm, hf, ha⟩
  · exact ⟨_, 3, by rw [hm, hf, ha]; exact e1, rfl⟩
  · exact ⟨_, 9, by rw [hm, hf, ha]; exact e2, rfl⟩
  · exact ⟨_, 15, by rw [hm, hf, ha]; exact e3, rfl⟩

/-- **The `bootExported` field of `f0_end_to_end`, in its type** (R15), under the boot premise
`BootsAtExports` as it is today (`f0_bootExported_of`). -/
theorem f0_bootExported {St World : Type} {pc : St → Nat} {ret : St → BitVec 64}
    {funs : FunSignatures} {bootRet : BitVec 64} {textLength : Nat} (model : NativeModel St World)
    {obj : Image}
    (linkTable : model.link.names = RunData.stF0.core.atom_table.val)
    (linkBuiltins : model.link.builtin 25 34 1 = true ∧ model.link.builtin 25 34 2 = true)
    (prepared : BeamcCore.Lift.ssa.program.lift_prepare RunData.stF0.beam =
      ok (.Ok RunData.planF0))
    (booting : model.BootsAtExports pc ret funs bootRet textLength)
    {img : Image} (agrees : DriverAgrees obj img)
    (image : img = Image.ofCompiled CompiledData.tablesF0) :
    ∀ source, SourceProgramOf model.link RunData.stF0.beam source →
      ∀ call process native, model.boot obj call process native →
        ∃ start, SourceBoot source call process start :=
  f0_bootExported_of model linkTable linkBuiltins prepared
    (fun _ _ _ booted => by
      obtain ⟨⟨b, eq⟩, _⟩ := booting
      rw [eq] at booted
      exact (ExportBoot.boot_entry booted).imp fun _ h => h.1)
    agrees image

/-- **The `exportsEntered` field of `f0_end_to_end`, in its type** (R15): the source boots only
at one of the three exports (row 4), and each has an entry in the loaded table (`entries_present`). -/
theorem f0_exportsEntered {World : Type} {link : Frontend.Linkage} {obj : Image}
    (linkTable : link.names = RunData.stF0.core.atom_table.val)
    (linkBuiltins : link.builtin 25 34 1 = true ∧ link.builtin 25 34 2 = true)
    (prepared : BeamcCore.Lift.ssa.program.lift_prepare RunData.stF0.beam =
      ok (.Ok RunData.planF0))
    {img : Image} (agrees : DriverAgrees obj img)
    (image : img = Image.ofCompiled CompiledData.tablesF0) :
    ∀ source, SourceProgramOf link RunData.stF0.beam source →
      ∀ call (process : Process World) (start : State World), SourceBoot source call process start →
        ∃ entry, obj.entries call.modAtom call.funAtom call.args.length = some entry := by
  intro source sourceOf call process start ⟨pc, exported, _⟩
  obtain ⟨facts, _⟩ := source_of linkTable linkBuiltins prepared sourceOf
  exact entries_present agrees image _ _ _ (exported_is_f0 facts exported)

end BeamcProofs.Top.F0.BootWitness
