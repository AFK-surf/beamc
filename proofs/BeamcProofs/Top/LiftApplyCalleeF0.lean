import BeamcProofs.Top.LiftApplyF0
import BeamcProofs.Top.LiftAdmitPlacedCall

/-! # `APPLY-CALLEE-AGREE` on F0 (V5)

`applyCalleeF0 : LiftHopGeneric.ApplyCalleeF0`: at an external call the lifter lowers to `apply`, the
source's `callExt m f` and the target's `callApply` of the atoms `m`, `f` go to the same place, as
the closure calls do (`LiftF0Sites.closure_callee`):

* the source's `invokeExport` of `m:f(values)` enters code, calls a builtin, raises, or unwraps
  `erlang:apply/2,3` (`LiftIndirect.Unwraps.cases_or_stuck`); on a state without handlers a raise
  exits (`raise_exits`), so where the source continues it enters code or calls a returning builtin;
* the target resolves the same key alike: an entry through `LiftB0Resolve.resolution_transfer` (the
  FunT signatures and the export classes of `ClosureTablesF0`), the two entered frames a callee
  entry (`calleeEntry_of_resolutions`, `ExportEntryF0`); a builtin through the export classes.
-/

namespace BeamcProofs.Top.LiftApplyCalleeF0

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftF0Sites

/-- **`APPLY-CALLEE-AGREE` on F0, proved** from the placed inputs. -/
theorem applyCalleeF0 (pi : PlacedInputs) : ApplyCalleeF0 := by
  intro World runtime core _ real lifted folded entry setting allowed tailBif
  intro s ready s' trace m f args mode values modOp funOp operands targetMode _ clear stackClear sameModule
    sourceAt sourceArgs step _ _ _ _
  obtain ⟨signatures, _, classes, _, _⟩ := pi.closureTables runtime core real lifted folded setting allowed tailBif
  have localEntry := localEntry_of_tables pi.closureTables setting allowed tailBif
  have classOf : ∀ x, folded.tables.exports m f values.length = x →
      (∀ pc, x ≠ .function pc) → lifted.tables.exports m f values.length = x := by
    intro x hx notFn
    have same := classes m f values.length
    simp only [LiftB0Resolve.classify, hx] at same
    cases x with
    | function pc => exact absurd rfl (notFn pc)
    | builtin =>
      cases e : lifted.tables.exports m f values.length <;> rw [e] at same <;> first | rfl | cases same
    | undefined =>
      cases e : lifted.tables.exports m f values.length <;> rw [e] at same <;> first | rfl | cases same
  rw [ext_call_source sourceAt sourceArgs] at step
  obtain ⟨_, step⟩ := LiftF0Sites.prepend_next step
  obtain ⟨_, step⟩ := LiftF0Sites.prepend_next step
  cases hApply : runtime.isApply m f values.length with
  | false =>
    cases hExp : folded.tables.exports m f values.length with
    | function pc =>
      have enters : LiftIndirect.Resolution runtime folded.tables.exports folded.tables.funs values
          (.apply (.atom m) (.atom f)) (.enter ⟨m, pc⟩ values) := .applyEntry hApply hExp
      obtain ⟨targetEntry, _, targetResolves⟩ := LiftB0Resolve.resolution_transfer enters signatures classes
      exact .enters enters targetResolves
        (calleeEntry_of_resolutions pi.exportEntry uniqueIds setting tailBif.codeFits tailBif.exportsNotBuiltin
          localEntry enters targetResolves)
    | builtin =>
      have targetBuiltin := classOf .builtin hExp (by intro _ h; cases h)
      cases invoked : runtime.bifStep s.process.world s.currentModule m f values with
      | mk outcome rest =>
        obtain ⟨world, bifTrace⟩ := rest
        cases outcome with
        | returned value => exact .builtin hExp targetBuiltin hApply sameModule invoked
        | raised exc =>
          exfalso
          have callResult : runtime.callBif (s.charge runtime 1).2.process (s.charge runtime 1).2.currentModule
              m f values = (.raised exc, { (s.charge runtime 1).2.process with world }, bifTrace) :=
            Runtime.callBif_of_bifStep invoked
          simp only [invokeExport_of_not_apply _ _ _ _ _ hApply, invokeResolved, hExp, callResult] at step
          obtain ⟨_, step⟩ := LiftF0Sites.prepend_next step
          exact raise_exits (s := { (s.charge runtime 1).2 with process := { (s.charge runtime 1).2.process with world } })
            clear stackClear step
    | undefined =>
      exfalso
      simp only [invokeExport_of_not_apply _ _ _ _ _ hApply, invokeResolved, hExp] at step
      exact raise_exits (s := (s.charge runtime 1).2) clear stackClear step
  | true =>
    rcases LiftIndirect.Unwraps.cases_or_stuck runtime folded.tables.exports folded.tables.funs m f values
        (s.charge runtime 1).2 mode hApply with ⟨cost, evs, inner, unwraps⟩ | stuck
    · have resolves : LiftIndirect.Resolution runtime folded.tables.exports folded.tables.funs values
          (.apply (.atom m) (.atom f)) (.unwrapped cost evs inner) := .appliedUnwrap hApply unwraps
      rw [unwraps.invokeExport hApply] at step
      simp only [LiftIndirect.Outcome.exec] at step
      obtain ⟨_, step⟩ := LiftF0Sites.prepend_next step
      obtain ⟨_, step⟩ := LiftF0Sites.prepend_next step
      cases inner with
      | enter entry passed =>
        obtain ⟨targetEntry, _, targetResolves⟩ :=
          LiftB0Resolve.resolution_transfer_unwrapped_enter resolves signatures classes
        exact .unwrapEnters resolves targetResolves
          (calleeEntry_of_unwrapped pi.exportEntry uniqueIds setting tailBif.codeFits tailBif.exportsNotBuiltin
            localEntry resolves targetResolves)
      | fault exc =>
        exfalso
        simp only [LiftIndirect.Outcome.exec] at step
        exact raise_exits (s := ((s.charge runtime 1).2.charge runtime cost).2) clear stackClear step
      | builtin m' f' xs =>
        cases invoked : runtime.bifStep s.process.world s.currentModule m' f' xs with
        | mk outcome rest =>
          obtain ⟨world, bifTrace⟩ := rest
          cases outcome with
          | returned value =>
            exact .unwrapBuiltin resolves
              (LiftB0Resolve.resolution_transfer_unwrapped_other (by intro _ _ h; cases h) resolves classes)
              sameModule invoked
          | raised exc =>
            exfalso
            have callResult : runtime.callBif ((s.charge runtime 1).2.charge runtime cost).2.process
                ((s.charge runtime 1).2.charge runtime cost).2.currentModule m' f' xs =
                (.raised exc, { ((s.charge runtime 1).2.charge runtime cost).2.process with world }, bifTrace) :=
              Runtime.callBif_of_bifStep invoked
            simp only [LiftIndirect.Outcome.exec, callResult] at step
            obtain ⟨_, step⟩ := LiftF0Sites.prepend_next step
            exact raise_exits (s := { ((s.charge runtime 1).2.charge runtime cost).2 with
              process := { ((s.charge runtime 1).2.charge runtime cost).2.process with world } }) clear stackClear step
      | unwrapped _ _ _ => cases unwraps
    · rw [stuck] at step
      cases step

end BeamcProofs.Top.LiftApplyCalleeF0
