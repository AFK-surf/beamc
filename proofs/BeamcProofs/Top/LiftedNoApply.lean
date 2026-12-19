import BeamcProofs.Top.ExportOrigin
import BeamcProofs.Opt.FullPassSound.Fold.CalleesNotApplyNames
import BeamcProofs.Opt.FullPassSound.TypedCalls

/-! # No export or builtin key of the lifted program is `erlang:apply/2,3`

The consumers of the no-apply fact off the headline read it from the lifter and the narrow check:

* the optimizer's callee fact `Fold.ExportsNotApplyUnder contract p` (the route's input, every stage
  derives its own from it through `Fold.ExportsWithin`) and `FoldRemoveUnreachableRegion`'s
  `ExportsNotApplyNamed source.atomTable input`: the lifter's `visible_exports` drops every
  BIF-first row (`core_exports_not_shadowed`, #1649), and `erlang:apply/2,3` is BIF first
  (`resolves_to_bif`);
* F1's `F1TailBifsNotApply`: the narrow check refuses a builtin tail call of `erlang:apply/2,3`
  (`NarrowFacts.noApplyBif_of_narrow`).

Each is read through the runtime's atom names, so the runtime must name the program's atom table
(`Fold.BuiltinReturns`, `Runtime.isApply_false_of_names`). -/

namespace BeamcProofs.Top.LiftedNoApply

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.FullPassSound

/-- **No export of the lifter's output is named `erlang:apply/2,3`** in its own atom table: the
row would be BIF first, and `visible_exports` keeps no shadowed row. -/
theorem exportsNotApplyNamed {beam : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (lifts : BeamcCore.Lift.ssa.program.lift_program beam = ok (.Ok core)) :
    Fold.ExportsNotApplyNamed core.atom_table.val core := by
  rintro ⟨m, f, a, id⟩ member ⟨hm, hf, ha⟩
  apply BootExportNarrow.core_exports_not_shadowed lifts _ member
  have arity : a = 2#u32 ∨ a = 3#u32 := by
    rcases ha with h | h
    · exact Or.inl (UScalar.eq_of_val_eq (by rw [h]; rfl))
    · exact Or.inr (UScalar.eq_of_val_eq (by rw [h]; rfl))
  rcases arity with rfl | rfl
  · exact ⟨"erlang", "apply", _, _, by rw [BeamcProofs.Ssa.deref_val]; exact hm,
      by rw [BeamcProofs.Ssa.deref_val]; exact hf,
      LiftBifSearch.deref_ok "erlang" (by decide +kernel), LiftBifSearch.deref_ok "apply" (by decide +kernel),
      LiftExportShadowed.export_shadowed_of_resolves (LiftBifSearch.resolves_of_search (a := 2#u32) (by decide +kernel))⟩
  · exact ⟨"erlang", "apply", _, _, by rw [BeamcProofs.Ssa.deref_val]; exact hm,
      by rw [BeamcProofs.Ssa.deref_val]; exact hf,
      LiftBifSearch.deref_ok "erlang" (by decide +kernel), LiftBifSearch.deref_ok "apply" (by decide +kernel),
      LiftExportShadowed.export_shadowed_of_resolves (LiftBifSearch.resolves_of_search (a := 3#u32) (by decide +kernel))⟩

/-- **The optimizer's callee fact on the lifter's output**, under any contract that pins the
runtime's atom names to the program's atom table (`Fold.BuiltinReturns` does). -/
theorem exportsNotApplyUnder {beam : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (lifts : BeamcCore.Lift.ssa.program.lift_program beam = ok (.Ok core))
    {contract : ProgramPassContract}
    (pinned : ∀ {World : Type} (runtime : Runtime World), contract runtime →
      runtime.atomNames = core.atom_table.val) :
    Fold.ExportsNotApplyUnder contract core := by
  intro World runtime valid
  rw [pinned runtime valid]
  exact exportsNotApplyNamed lifts

/-- `FoldRemoveUnreachableRegion.exportsNotApply` for a region run on the lifter's output: the
lowered program's atom table is the core's. -/
theorem exportsNotApplyNamed_lowered {beam : BeamcCore.Lift.beam.BeamProgram}
    {core : ssa.SsaProgram} {external : Exports} {source : FullSsa.Program}
    (lifts : BeamcCore.Lift.ssa.program.lift_program beam = ok (.Ok core))
    (lowered : Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some source) :
    Fold.ExportsNotApplyNamed source.atomTable core := by
  rw [(Opt.Extracted.CoreToFullSsa.program_tables lowered).1]
  exact exportsNotApplyNamed lifts

/-- **F1's builtin tail calls are not `erlang:apply/2,3`** for a narrow-checked program whose
atom table the runtime names (`CALL-NO-APPLY-BIF`, the tail half). -/
theorem f1TailBifsNotApply {World : Type} {prog : BeamcCore.Lift.beam.BeamProgram}
    {core : ssa.SsaProgram} {runtime : Runtime World}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ()))
    (agree : runtime.atomNames = core.atom_table.val) :
    BeamcProofs.SsaSym.F1TailBifsNotApply core runtime := by
  intro i f found blk mem m n xs term
  apply Runtime.isApply_false_of_names agree
  have off := NarrowFacts.noApplyBif_of_narrow narrow f (List.mem_of_getElem? found) blk mem m n xs term
  simpa only [BeamcProofs.Ssa.deref_val] using off

end BeamcProofs.Top.LiftedNoApply
