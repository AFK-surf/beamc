import BeamcProofs.Opt.FullPassSound.All12.BranchModel
import BeamcProofs.Opt.FullPassSound.All12.AutoBoundary

namespace BeamcProofs.Opt.FullPassSound.BranchAndExitWitnesses

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Frontend Spec FullMachine
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Opt.Extracted
open WitnessInputs
open BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass (mkCoreProg)

/-- Stage 1: bridge decoded `branchFullSsa` (`branchBeamBytes`) to `branchBeforeFullSsa`. -/
theorem bridgeBranchToCoreStage :
    ProductionOptStage (fun _ => True) branchFullSsa branchBeforeFullSsa := by
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, branchFullSsa_exports_eq, branchBeforeFullSsa_exports_eq]
        by_cases h : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
        · simp [h]; split <;> rfl
        · simp [h]
      signatures := by simp [branchFullSsa_funs_eq, branchBeforeFullSsa_funs_eq]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, branchFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, branchBeforeFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at hs ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at hs ht
          cases hs; cases ht
          cases hargs : call.args with
          | nil => simp [hargs] at ha
          | cons v xs =>
            cases xs with
            | cons _ _ => simp [hargs] at ha
            | nil =>
              obtain ⟨kp, hPdone⟩ := branchFullSsa_runs runtime process v
              have ⟨hQcases, _, _⟩ := branchCoreFullSsa_steps runtime branchBeforeFullSsa
                rfl rfl rfl rfl rfl rfl rfl rfl process v
              exact branch_refines_of_quiet_return runtime hPdone hQcases
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering branchBefore_lower (fun {_} runtime _ _ call process {_ _} _ ht _ => by
      simp only [ExportedCall.entry, branchBeforeFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at ht
          cases ht
          cases hargs : call.args with
          | nil => simp [hargs] at ha
          | cons v xs =>
            cases xs with
            | cons _ _ => simp [hargs] at ha
            | nil =>
              have ⟨_, _, hNoInf⟩ := branchCoreFullSsa_steps runtime branchBeforeFullSsa
                rfl rfl rfl rfl rfl rfl rfl rfl process v
              intro states events hInf
              exact (hNoInf states events hInf).elim
        · simp [hacc] at ht
      · simp [h] at ht))

/-- Stage 2: real Aeneas-extracted `opt.rewrite.remove_unreachable` (`branchRemoveUnreachable_eval`,
strictly deleting dead block 3 with `branchAfterFn_ne_before`). -/
theorem branchRemoveUnreachableStage :
    ProductionOptStage (fun _ => True) branchBeforeFullSsa branchAfterFullSsa := by
  have _hRun := branchRemoveUnreachable_eval
  have _hNe := branchAfterFn_ne_before
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, branchBeforeFullSsa_exports_eq, branchAfterFullSsa_exports_eq]
      signatures := by simp [branchBeforeFullSsa_funs_eq, branchAfterFullSsa_funs_eq]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, branchBeforeFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, branchAfterFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at hs ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at hs ht
          cases hs; cases ht
          cases hargs : call.args with
          | nil => simp [hargs] at ha
          | cons v xs =>
            cases xs with
            | cons _ _ => simp [hargs] at ha
            | nil =>
              have ⟨_, ⟨kp, hPdone⟩, _⟩ := branchCoreFullSsa_steps runtime branchBeforeFullSsa
                rfl rfl rfl rfl rfl rfl rfl rfl process v
              have ⟨hQcases, _, _⟩ := branchCoreFullSsa_steps runtime branchAfterFullSsa
                rfl rfl rfl rfl rfl rfl rfl rfl process v
              exact branch_refines_of_quiet_return runtime hPdone hQcases
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering branchAfter_lower (fun {_} runtime _ _ call process {_ _} _ ht _ => by
      simp only [ExportedCall.entry, branchAfterFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at ht
          cases ht
          cases hargs : call.args with
          | nil => simp [hargs] at ha
          | cons v xs =>
            cases xs with
            | cons _ _ => simp [hargs] at ha
            | nil =>
              have ⟨_, _, hNoInf⟩ := branchCoreFullSsa_steps runtime branchAfterFullSsa
                rfl rfl rfl rfl rfl rfl rfl rfl process v
              intro states events hInf
              exact (hNoInf states events hInf).elim
        · simp [hacc] at ht
      · simp [h] at ht))

end BeamcProofs.Opt.FullPassSound.BranchAndExitWitnesses
