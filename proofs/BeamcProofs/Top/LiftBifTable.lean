import BeamcProofs.Top.LiftF0Import

/-! # The linked program calls a BIF-first name as a builtin

`exports_builtin`: a name the compiler resolves BIF first (`resolves_to_bif`), other than `erlang:apply`, is a
builtin of the linked lifted program. The lifter exports no such name (`visible_exports`), and the runtime
registers it (`OtpBifTableN`, TCB row `R-RT-BIFTABLE`).
-/

namespace BeamcProofs.Top.LiftBifTable

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports
open BeamcProofs.Top.LiftHopGeneric

theorem exports_builtin {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (bifs : OtpBifTableN real.link real.link.names)
    {m f : Nat} {modText funText : String} {modView funView : Str} {arity : U32}
    (modName : real.link.names[m]? = some modText) (funName : real.link.names[f]? = some funText)
    (modBytes : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref modText = ok modView)
    (funBytes : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref funText = ok funView)
    (isBif : BeamcCore.Lift.ssa.bifs.resolves_to_bif modView funView arity = ok true)
    (notApply : ¬ (modText = "erlang" ∧ funText = "apply")) :
    lifted.tables.exports m f arity.val = .builtin := by
  have names : (alloc.vec.Vec.deref core.atom_table).val = real.link.names := by
    rw [BeamcProofs.Ssa.deref_val, real.linkNames]
  have shadowed : ∀ r : Row, r.1.val = m → r.2.1.val = f → r.2.2.1.val = arity.val →
      Shadowed (alloc.vec.Vec.deref core.atom_table) r := by
    intro r e1 e2 e3
    have same : r.2.2.1 = arity := UScalar.eq_of_val_eq e3
    refine ⟨modText, funText, modView, funView, ?_, ?_, modBytes, funBytes, ?_⟩
    · rw [names, e1]; exact modName
    · rw [names, e2]; exact funName
    · rw [same]; exact LiftExportShadowed.export_shadowed_mode_of_shadowed
        (LiftExportShadowed.export_shadowed_of_resolves isBif)
  have builtin : real.link.builtin m f arity.val = true :=
    bifs m f arity.val
      ⟨modView, funView, arity, ⟨modText, funText, rfl, modName, funName, modBytes, funBytes⟩,
        LiftExportShadowed.export_shadowed_mode_of_shadowed (LiftExportShadowed.export_shadowed_of_resolves isBif)⟩
      (fun ⟨erl, app, _⟩ => notApply
        ⟨Option.some.inj (modName.symm.trans erl), Option.some.inj (funName.symm.trans app)⟩)
  obtain ⟨_, _, _, _, atoms, _, ⟨_, _, visible⟩, _⟩ := LiftProgram.lift_program_tables real.lifts
  have noShadow : ∀ r ∈ core.exports.val, ¬ Shadowed (alloc.vec.Vec.deref core.atom_table) r := by
    intro r member
    rw [visible_exports_filter visible] at member
    have kept := (List.mem_filter.mp member).2
    rw [← atoms] at kept
    simpa using kept
  rw [LiftF0Import.lifted_exports_of_none setting.links (exportId_none_of_shadowed noShadow shadowed)]
  exact Top.linkExternal_builtin builtin

end BeamcProofs.Top.LiftBifTable
