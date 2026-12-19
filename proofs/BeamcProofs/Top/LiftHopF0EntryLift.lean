import BeamcProofs.Top.LiftHopF0EntrySized

/-! **`ENTRY-LIFT-F0` (Front C, with C2).** Every linked lift of a real F0 output has the boot
shape `EntryLiftFacts`: `setup`, `width` and `entryBlock` (`LiftHopF0EntrySetup`), `sized` and
`paramsDistinct` (`LiftHopF0EntrySized`), with the row-count bound `fits` and the value-count
bound of `paramsDistinct` as named inputs. -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa

/-- **Named input (C2, `EntryLiftFacts.fits`).** A linked lift of a real F0 output emits fewer
rows than `NONE`. -/
def EntryFitsF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram),
    Setting runtime core real lifted folded → F0Only real → F0CodeFits real →
    ∀ (f : BeamcCore.Opt.ssa.SsaFunction) (linked : LiftMixed.LinkedLift core f),
      linked.emitted.blocks.val.length < BeamcCore.Opt.ssa.verify.NONE.val

/-- **Named input (READ-WIDTH, `LinkedLift.types`).** A linked lift has fewer than `2 ^ 32`
values: the production `ids_fit_u32` check of `lift_function`. -/
def EntryTypesF0 : Prop :=
  ∀ {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {f : BeamcCore.Opt.ssa.SsaFunction}
    (linked : LiftMixed.LinkedLift core f), linked.emitted.val_types.val.length ≤ U32.max

/-- **Input (frames switch, F-A; `ENTRY-ARITY-F0`).** A linked lift of a real F0 output has an arity
inside the X area's cap (`MAX_REG + 2`), so the entry's parameters fit the X bank whatever the Y
area (`compute_layout_arity`). -/
def EntryArityF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram),
    Setting runtime core real lifted folded → F0Only real →
    ∀ (f : BeamcCore.Opt.ssa.SsaFunction) (linked : LiftMixed.LinkedLift core f),
      linked.ready.fi.arity.val ≤ 1026

/-- **`ENTRY-LIFT-F0`.** -/
theorem entryLiftF0_of (arity : EntryArityF0)
    (labelDefs : LabelDefsF0) (fits : EntryFitsF0) (types : EntryTypesF0) : EntryLiftF0 := by
  intro World runtime core _ real lifted folded setting f0 codeFits f linked
  have mem := linked_module_mem setting linked
  exact
    { fits := fits runtime core real lifted folded setting f0 codeFits f linked
      width := entryLift_width linked (codeFits _ mem)
      sized := fun _ _ _ _ _ _ _ allocated arguments installed planned jump =>
        entryLift_sized linked allocated arguments installed planned jump
      paramsDistinct := entryLift_paramsDistinct linked (types linked)
      entryBlock := fun entryLabel label b readRun named =>
        entryLift_entryBlock labelDefs setting codeFits linked entryLabel label b readRun named
      setup := fun _ _ _ _ _ _ _ allocated arguments installed planned jump =>
        entryLift_setup linked (arity runtime core real lifted folded setting f0 f linked)
          allocated arguments installed planned jump }

end BeamcProofs.Top.LiftHopGeneric
