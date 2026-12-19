import BeamcProofs.Top.CutStmt
import BeamcProofs.Top.Closure

/-!
# `CUT-FRONT` (V5): the front half of the CUT build's headline

`openCut_all : Stmt.openCut`: a CUT run (`CertifiedRunCut`, `cutMode`) has the runtime's atom table,
is in the fragment and meets `OpenObligations` at `cutMode`, given the backend composition at
every backend interface (`Stmt.composeCut`'s conclusion, LV).

Every stage interface but the selection reads the build mode only through `CertMode`
(`compile_program_with`'s and `lower_program_mode`'s `mode & CERTIFIED`, the lifter's
`mode & CERTIFIED_BUILD == CERTIFIED_BUILD`): the stage lemmas are
stated at any `CertMode` mode and `generalObligations` proves them there (`Top/General.lean`,
`openObligations_at`). The one selection fact the front end reads, the selected function's header
(`ImageFuns.sel_header`: its id, arity and the function bound, for `IMAGE-DATA`), is the strict
linear checker's at `certifiedMode` and `check_program_cut`'s header check at `cutMode`
(`ImageFuns.sel_header_cut`, #1651c-(a)).
-/

namespace BeamcProofs.Top.General

open Aeneas Aeneas.Std Result
open BeamcProofs.Top
open BeamcProofs.Sim BeamcProofs.Sim.EndToEnd

/-- The CUT mode passes `lower_rt`'s certified test (`mode & build_mode::CERTIFIED != 0` in
`lower_program_mode`). -/
theorem cutMode_lowerRt : cutMode &&& BeamcCore.LowerRt.build_mode.CERTIFIED ≠ 0#u64 := by
  unfold cutMode BeamcCore.Orch.build_mode.CERTIFIED_BUILD BeamcCore.Orch.build_mode.CERTIFIED
    BeamcCore.Orch.build_mode.OPT_VERIFY BeamcCore.Orch.build_mode.CUT_SWITCH
    BeamcCore.LowerRt.build_mode.CERTIFIED
  decide

/-- The CUT mode passes the lifter's certified test, so a CUT run's lift is the certified build's
(`LiftExportShadowed.lift_program_mode_certified`). -/
theorem cutMode_lifts :
    cutMode &&& BeamcCore.Lift.build_mode.CERTIFIED_BUILD =
      BeamcCore.Lift.build_mode.CERTIFIED_BUILD := by
  unfold cutMode BeamcCore.Orch.build_mode.CERTIFIED_BUILD BeamcCore.Orch.build_mode.CERTIFIED
    BeamcCore.Orch.build_mode.OPT_VERIFY BeamcCore.Orch.build_mode.CUT_SWITCH
    BeamcCore.Lift.build_mode.CERTIFIED_BUILD BeamcCore.Lift.build_mode.CERTIFIED
    BeamcCore.Lift.build_mode.OPT_VERIFY
  decide

instance : CertMode cutMode := ⟨certified_cutMode, cutMode_lowerRt, cutMode_lifts⟩

/-- A CUT run is a run at `cutMode` (`CertifiedRunCut` is `CertifiedRun` at `cutMode`). -/
theorem CertifiedRunCut.run {prod : Production} {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image}
    (run : CertifiedRunCut prod raw target witness st img) :
    CertifiedRun prod raw target witness st img cutMode := run

/-- **`CUT-FRONT`, proved**: every stage obligation of a CUT run but the backend composition, from
`generalObligations` at `cutMode` (`openObligations_at`), with the names from `IMAGE-ATOMS` and the
loader clause as `endToEnd_x86` takes them. -/
theorem openCut_all : Stmt.openCut := by
  intro World prod raw witness st img obj model bootRet literals run agrees env compose
  have run' := run.run
  have names : model.link.names = st.core.atom_table.val :=
    env.loads.trans (agrees.2.2.2.1.trans (imageAtoms_general generalObligations run'))
  exact ⟨names, inFragment_general (isa := x86LTSR obj.text obj.relocs model.link.dataAddr) (model := model)
    generalObligations run' names,
    openObligations_at generalObligations run' agrees names env (fun parts => compose parts)⟩

end BeamcProofs.Top.General
