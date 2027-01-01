import BeamcProofs.Top.CutStmtSync
import BeamcProofs.Top.LowHop

/-!
# `lowHop_sync_all` for the CUT build (`Wall 1 A2`)

Exact `SyncStep`-preserving analogue of `Top/General.lean:lowHop_all`, proving
`StageResumableSync` for `lower_rt` in `cutMode` directly from `Top.LowHop.lowHop_generic_sync`.
-/

namespace BeamcProofs.Top.CutLowHopSync

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Top
open BeamcProofs.Top.General
open BeamcProofs.Top.CutStmtSync
open BeamcProofs.Opt.Extracted

/-- The CUT mode passes `lower_rt`'s certified test (`mode & build_mode::CERTIFIED != 0`). -/
theorem cutMode_lowerRt' : cutMode &&& BeamcCore.LowerRt.build_mode.CERTIFIED ≠ 0#u64 := by
  unfold cutMode BeamcCore.Orch.build_mode.CERTIFIED_BUILD BeamcCore.Orch.build_mode.CERTIFIED
    BeamcCore.Orch.build_mode.OPT_VERIFY BeamcCore.Orch.build_mode.CUT_SWITCH
    BeamcCore.LowerRt.build_mode.CERTIFIED
  decide

/-- **`lowHop` for every CUT run, preserving explicit `SyncStep`** (`StageResumableSync`). -/
theorem lowHop_sync_all {World : Type} (isa : Spec.Mach.LTS) (model : NativeModel isa.St World)
    (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (run : CertifiedRunCutSync prod raw target witness st img)
    (input : FullSsa.Program)
    (inLinks : CoreToFullSsa.programExt st.core (linkExternal model.link) (some st.funIndex) = some input) :
    StageResumableSync model.runtime (commutesOf model.link.names) drainPrefix
      (linkExternal model.link) (some st.funIndex) st.optimized (loweredProgram st.optimized st.low) := by
  obtain ⟨_, _, _, spec, _, _⟩ := run
  have hcert : certified cutMode = true := by
    unfold certified cutMode BeamcCore.Orch.build_mode.CERTIFIED_BUILD BeamcCore.Orch.build_mode.CERTIFIED
      BeamcCore.Orch.build_mode.OPT_VERIFY BeamcCore.Orch.build_mode.CUT_SWITCH
    decide
  have hlifts :
      cutMode &&& BeamcCore.Lift.build_mode.CERTIFIED_BUILD =
        BeamcCore.Lift.build_mode.CERTIFIED_BUILD := by
    unfold cutMode BeamcCore.Orch.build_mode.CERTIFIED_BUILD BeamcCore.Orch.build_mode.CERTIFIED
      BeamcCore.Orch.build_mode.OPT_VERIFY BeamcCore.Orch.build_mode.CUT_SWITCH
      BeamcCore.Lift.build_mode.CERTIFIED_BUILD BeamcCore.Lift.build_mode.CERTIFIED
      BeamcCore.Lift.build_mode.OPT_VERIFY
    decide
  letI : CertMode cutMode := ⟨hcert, cutMode_lowerRt', hlifts⟩
  have hopt : st.optimized = st.core := by
    have h := spec.optimized
    unfold OptimizeStep at h
    rw [if_pos hcert] at h
    exact h.2
  refine lowHop_generic_sync model.runtime cutMode_lowerRt' spec.lowered (hopt ▸ inLinks) ?_
    spec.optimizedIds
  intro f _ n arity pc found
  unfold linkExternal at found
  split at found <;> cases found

end BeamcProofs.Top.CutLowHopSync
