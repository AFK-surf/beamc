import BeamcProofs.Opt.FullPassSound.Licm.BranchFlow
import BeamcProofs.Opt.FullPassSound.Licm.PrimitiveFlow
import BeamcProofs.Opt.FullPassSound.Licm.RoundNonlocal

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Gvn

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

theorem RoundPhase.step {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) (conditions : RoundConditions insertion runtime)
    {old new : State World} (phase : RoundPhase insertion runtime old new)
    (oldReached : ProgramReachable runtime source old) (newReached : ProgramReachable runtime target new) :
    RoundStep insertion runtime old new := by
  cases phase with
  | reused active selected callers same facts preheader atTerm evaluated preserves control =>
    exact RoundPhase.reused_step rows conditions active selected callers same facts preheader atTerm oldReached
      evaluated preserves control
  | ordinary active callers same facts retained ordinary =>
    obtain ⟨body, read, _⟩ := active.location
    have supported := reference_code_shape linked.lowerSource read
    cases body with
    | ext _ => exact False.elim supported
    | prim body =>
      exact active.primitive_step rows conditions callers same facts retained ordinary oldReached newReached read
    | control term =>
      by_cases nonlocal : ssaLocalBlock (.control term) = false
      · exact active.nonlocal_step rows conditions callers same facts retained oldReached read nonlocal
      · cases term
        case condBr => exact active.branch_step rows conditions callers same facts retained ordinary oldReached newReached read
        case checkReductions => exact active.reductions_step rows conditions callers same facts retained oldReached read
        all_goals first | exact (nonlocal rfl).elim | exact supported.elim

end BeamcProofs.Opt.FullPassSound.Licm
