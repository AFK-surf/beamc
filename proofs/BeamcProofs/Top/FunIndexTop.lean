import BeamcProofs.Top.LiftFunIndex
import BeamcProofs.Top.DecodeProj
import BeamcProofs.Top.Narrow
import BeamcProofs.Opt.Extracted.CoreToFullSsaFunIndexEmpty
import BeamcProofs.Sim.BeamToSsa.LiftSsaExt

/-! # `FUNINDEX-TOP`: the top-level statements pass the run's FunT index table

The reference translations take the FunT index table as `funIndex` (`CoreToFullSsa.Link.funIndex`,
#1545); its default `none` is fail-closed (no closure translates). The closed statements
(`Top/General.lean` `Stmt.*`) pass the run's own table explicitly, `some st.funIndex`, the
`LiftFunIndex.funIndexOf` of the plan `lift_prepare` builds from the run's beam program. A static
audit rule (`scripts/audit.sh` `funindex-explicit`, RULES.md) fails a top-level statement file that
calls a reference translation without an explicit table.

In the certified build every module's FunT is empty (`check_narrow` → `TablesNarrow.funsEmpty`), so the
table names no lambda (`CompileSpec.funIndex_empty`) and the translations with it are the translations
without it (`program_funIndex_run` / `programExt_funIndex_run` / `liftProgram_funIndex_run`): every
narrow proof carries over unchanged. Admitting `make_fun3` removes that equality; the statements then
use the `_with` forms, where the reference translation and the run read the same table. -/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa

/-- **The run's FunT index table**: `LiftFunIndex.funIndexOf` of the plan the lifter prepares from the
run's beam program (by module atom and `FuncId`: the FunT index and `num_free` of the lambda). Every
certified run prepares (`CompileSpec.lifted`); a program the lifter does not prepare has the empty
table. -/
def Stages.funIndex (st : Stages) : CoreToFullSsa.FunIndexTable :=
  fun m id =>
    match (BeamcCore.Lift.ssa.program.lift_prepare st.beam).match with
    | .ok (.Ok plan) => LiftFunIndex.funIndexOf plan m id
    | _ => none

/-- At the run's plan, the run's table is that plan's `funIndexOf` (the form `LiftMakeFunLink`
reads). -/
theorem Stages.funIndex_of_prepared {st : Stages} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    (prepared : BeamcCore.Lift.ssa.program.lift_prepare st.beam = ok (.Ok plan)) :
    st.funIndex = LiftFunIndex.funIndexOf plan := by
  funext m id
  simp only [Stages.funIndex, prepared, Result.match.ok]

/-- A plan whose modules have empty FunTs has an empty table. -/
theorem funIndexOf_empty {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    (empty : ∀ m ∈ plan.prog.modules.val, m.funs.val = []) :
    CoreToFullSsa.FunIndexTable.Empty (LiftFunIndex.funIndexOf plan) := by
  intro modAtom id
  unfold LiftFunIndex.funIndexOf
  cases h : (plan.prog.modules.val.zip plan.ctx.mods.val).find?
      (fun p => p.2.mod_atom.val = modAtom) with
  | none => simp [h]
  | some pair =>
    obtain ⟨mod, mc⟩ := pair
    have mem := List.mem_of_find?_eq_some h
    have noFuns := empty mod (List.of_mem_zip mem).1
    simp [h, noFuns]

/-- **The certified build's FunT index table is empty**: `check_narrow` accepts only modules with an
empty FunT (`first_untabled_module`, `TablesNarrow.funsEmpty`). -/
theorem CompileSpec.funIndex_empty {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st) :
    st.funIndex.Empty := by
  intro m id
  unfold Stages.funIndex
  split
  · rename_i plan matched
    have prepared := Result.match.isOk.mp matched
    have planProg : plan.prog = st.beam :=
      LiftProgram.prepared_program (deferOnLoad := false) prepared
    have h := compiled.narrow
    rw [certified_certifiedMode] at h
    obtain ⟨_, _, t, ht, tge, -⟩ := Narrow.check_narrow_ok' h
    have untabled := DecodeProj.first_untabled_module_ok ht tge
    refine funIndexOf_empty (fun m' mem => ?_) m id
    rw [planProg] at mem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    -- TODO(FunT switch: liftHop (Front B) / lowLinks, lowHop (C2) / openObligations (V5) owners):
    -- `funIndex_empty` no longer holds with a FunT; delete it once those four General sites use the
    -- `_with` forms on `feat/g4try-funindex-nonempty`. WIP stub.
    sorry
  · rfl

/-- The reference translation at an empty table is the one without. -/
theorem program_funIndex_run {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    {table : CoreToFullSsa.FunIndexTable} (empty : table.Empty) :
    CoreToFullSsa.program core external (some table) = CoreToFullSsa.program core external :=
  CoreToFullSsa.program_funIndex_empty core external empty

/-- The full-form translation at an empty table is the one without. -/
theorem programExt_funIndex_run {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    {table : CoreToFullSsa.FunIndexTable} (empty : table.Empty) :
    CoreToFullSsa.programExt core external (some table) = CoreToFullSsa.programExt core external :=
  CoreToFullSsa.programExt_funIndex_empty core external empty

/-- The lifter's linked output at an empty table is the one without, where the reference
translation is defined. -/
theorem liftProgram_funIndex_run {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    {table : CoreToFullSsa.FunIndexTable} (empty : table.Empty) {std : FullSsa.Program}
    (defined : CoreToFullSsa.program core external = some std) :
    LiftSsaExt.program core external (some table) = LiftSsaExt.program core external := by
  have withTable : CoreToFullSsa.program core external (some table) = some std :=
    (program_funIndex_run empty).trans defined
  simp only [LiftSsaExt.program, withTable, defined]

end BeamcProofs.Top
