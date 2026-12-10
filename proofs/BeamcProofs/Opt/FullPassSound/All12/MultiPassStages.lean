import BeamcProofs.Opt.FullPassSound.All12.MultiPassModel
import BeamcProofs.Opt.FullPassSound.All12.ExtractedStages

set_option Elab.async false

namespace BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass

open Aeneas Aeneas.Std Result beamc_core
open Frontend Spec FullMachine
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open WitnessInputs

private def mpIdReloc : Opt.Extracted.ProgramSimulation.Relocation where
  points p q := p = q
  slots _ _ r := some r
  injective _ _ _ _ _ h1 h2 := Option.some.inj (h1.trans h2.symm)

/-- Stage 2 (CFG dead-block elimination family): lifts real `multiPass_remove_unreachable_run`
via `ProductionOptStage.ofRemoveUnreachableClosed` (3 blocks → 2 blocks, proved `≠`). -/
theorem multiPassRemoveUnreachableStage :
    ProductionOptStage (fun _ => True) multiPassFullSsa afterRemoveUnreachableFullSsa :=
  ProductionOptStage.ofRemoveUnreachableClosed multiPass_remove_unreachable_run
    afterRemoveUnreachable_lower
    { exports := fun call => by
        simp only [ExportedCall.entry, multiPassFullSsa_exports_eq, afterRemoveUnreachableFullSsa_exports_eq]
      signatures := congrArg funSignatures
        (afterRemoveUnreachableFullSsa_funs_eq.trans multiPassFullSsa_funs_eq.symm)
      atoms := rfl }
    (fun {World} runtime _ _ call process {t s} _ ht hs => by
      obtain ⟨hptT, _, _, hlen⟩ := mpEntry_eq afterRemoveUnreachableFullSsa_exports_eq ht
      obtain ⟨hptS, _, _, _⟩ := mpEntry_eq multiPassFullSsa_exports_eq hs
      subst hptT; subst hptS
      refine ⟨mpIdReloc, ?_, ?_, ?_⟩
      · exact ⟨⟨rfl, fun _ _ h => by cases h; rfl, rfl, rfl, rfl, rfl⟩, .nil, rfl⟩
      · intro hEq
        exact (multiPassCoreFn_ne_afterRemoveUnreachable hEq.symm).elim
      · intro _ u v hreach hagree
        have hpt : u.frame.point = v.frame.point := hagree.frame.location
        have hregs : ∀ r, u.frame.regs r = v.frame.regs r := fun r => hagree.frame.regs r r rfl
        by_cases hm : v.currentModule = 0
        · have hmU : u.currentModule = 0 := by
            change u.frame.point.modAtom = 0
            rw [hpt]; exact hm
          match hpc : v.frame.point.pc with
          | 0 =>
            have hpcU : u.frame.point.pc = 0 := by rw [hpt]; exact hpc
            have hSrc0 : Opt.Extracted.CoreToFullSsa.codeAt multiPassFullSsa u =
                some (.control (.condBr (.constant (.bool true)) ⟨1, [(2, .param 1)]⟩ ⟨1, [(2, .param 1)]⟩)) := by
              unfold Opt.Extracted.CoreToFullSsa.codeAt
              rw [hmU, hpcU]; rfl
            have hTgt0 : Opt.Extracted.CoreToFullSsa.codeAt afterRemoveUnreachableFullSsa v =
                some (.control (.condBr (.constant (.bool true)) ⟨1, [(2, .param 1)]⟩ ⟨1, [(2, .param 1)]⟩)) := by
              unfold Opt.Extracted.CoreToFullSsa.codeAt
              rw [hm, hpc]; rfl
            cases hargs : call.args with
            | nil => simp [hargs] at hlen
            | cons x xs =>
              cases xs with
              | cons _ _ => simp [hargs] at hlen
              | nil =>
                have hvEq : v = State.initial ⟨0, 0⟩ process [x] := by
                  rcases hreach with ⟨_, _, _, hvsteps, _⟩
                  rw [hargs] at hvsteps
                  cases hvsteps with
                  | refl => rfl
                  | next hst1 hrest =>
                    rw [afterRemoveUnreachableFullSsa_step0] at hst1
                    injection hst1 with _ hmid
                    rw [← hmid] at hrest
                    cases hrest with
                    | refl => simp [mpMidState, State.atPc] at hpc
                    | next hst2 _ =>
                      rw [afterRemoveUnreachableFullSsa_step1] at hst2
                      cases hst2
                refine Opt.Extracted.ProgramSimulation.Site.conditional
                  (choose := true) (read := [(2, x)]) hSrc0 hTgt0 (.constant (.bool true)) rfl ?_
                refine ⟨by simp [hvEq, Opt.Extracted.InstDceFull.readArguments, State.initial,
                    FullSsa.Operand.read], .cons ⟨rfl, .register rfl⟩ .nil, ?_,
                  fun _ _ h => by cases h; exact hregs _⟩
                change ({ u.frame.point with pc := 1 } : Point) = { v.frame.point with pc := 1 }
                rw [hpt]
          | 1 =>
            have hpcU : u.frame.point.pc = 1 := by rw [hpt]; exact hpc
            have hSrc1 : Opt.Extracted.CoreToFullSsa.codeAt multiPassFullSsa u =
                some (.control (.retMany [.param 3])) := by
              unfold Opt.Extracted.CoreToFullSsa.codeAt
              rw [hmU, hpcU]; rfl
            have hTgt1 : Opt.Extracted.CoreToFullSsa.codeAt afterRemoveUnreachableFullSsa v =
                some (.control (.retMany [.param 3])) := by
              unfold Opt.Extracted.CoreToFullSsa.codeAt
              rw [hm, hpc]; rfl
            exact Opt.Extracted.ProgramSimulation.Site.returns hSrc1 hTgt1
              (.cons (.register rfl) .nil)
          | n + 2 =>
            apply Opt.Extracted.ProgramSimulation.Site.missing
            unfold Opt.Extracted.CoreToFullSsa.codeAt
            rw [hm, hpc]
            have hlen : (afterRemoveUnreachableFullSsa.blocks 0).size = 2 := rfl
            exact Array.getElem?_eq_none (by omega)
        · apply Opt.Extracted.ProgramSimulation.Site.missing
          unfold Opt.Extracted.CoreToFullSsa.codeAt
          rw [afterRemoveUnreachableFullSsa_blocks_ne hm]
          simp)

/-- Stage 3 (Block-parameter forwarding / rewrite family): lifts real
`multiPass_forward_params_run` via `ProductionOptStage.ofForwardRewriteClosed`
(forwards param `1 → 0`, proved `≠`). -/
theorem multiPassForwardParamsStage :
    ProductionOptStage (fun _ => True) afterRemoveUnreachableFullSsa afterForwardParamsFullSsa :=
  ProductionOptStage.ofForwardRewriteClosed ⟨_, _, multiPass_forward_params_run⟩
    afterForwardParams_lower
    { exports := fun call => by
        simp only [ExportedCall.entry, afterRemoveUnreachableFullSsa_exports_eq,
          afterForwardParamsFullSsa_exports_eq]
      signatures := congrArg funSignatures
        (afterForwardParamsFullSsa_funs_eq.trans afterRemoveUnreachableFullSsa_funs_eq.symm)
      atoms := rfl }
    (fun {World} runtime _ _ call process {t s} _ ht hs => by
      obtain ⟨hptT, _, _, hlen⟩ := mpEntry_eq afterForwardParamsFullSsa_exports_eq ht
      obtain ⟨hptS, _, _, _⟩ := mpEntry_eq afterRemoveUnreachableFullSsa_exports_eq hs
      subst hptT; subst hptS
      cases hargs : call.args with
      | nil => simp [hargs] at hlen
      | cons x xs =>
        cases xs with
        | cons _ _ => simp [hargs] at hlen
        | nil =>
          have href : Opt.Extracted.ForwardRewrite.Refines runtime
              afterRemoveUnreachableFullSsa afterForwardParamsFullSsa
              (State.initial ⟨0, 0⟩ process [x]) (State.initial ⟨0, 0⟩ process [x]) :=
            refines_of_returns runtime
              (Or.inr ⟨_, afterRemoveUnreachableFullSsa_step0 runtime process x,
                afterRemoveUnreachableFullSsa_step1 runtime process x⟩)
              (Or.inr ⟨_, afterForwardParamsFullSsa_step0 runtime process x,
                afterForwardParamsFullSsa_step1 runtime process x⟩)
          have hrefRefl : Opt.Extracted.ForwardRewrite.Refines runtime
              afterForwardParamsFullSsa afterForwardParamsFullSsa
              (State.initial ⟨0, 0⟩ process [x]) (State.initial ⟨0, 0⟩ process [x]) :=
            ⟨fun _ h => h, fun fuel tr fin h => ⟨fuel, tr, h, rfl⟩⟩
          refine ⟨fun _ _ _ => ⟨afterForwardParamsFullSsa, afterForwardParamsFullSsa,
              State.initial ⟨0, 0⟩ process [x], State.initial ⟨0, 0⟩ process [x],
              href, hrefRefl, hrefRefl⟩,
            ?_, ?_, ?_, ?_⟩
          · exact fun u v =>
              (u = State.initial ⟨0, 0⟩ process [x] ∧ v = State.initial ⟨0, 0⟩ process [x]) ∨
              (u = mpMidState process x ∧ v = (State.initial ⟨0, 0⟩ process [x]).atPc 1)
          · exact fun _ _ => 0
          · exact Or.inl ⟨rfl, rfl⟩
          · intro u v _ hrel v' events hstep
            rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [afterForwardParamsFullSsa_step0] at hstep
              injection hstep with hev hv'
              subst hev; subst hv'
              exact ⟨1, [], mpMidState process x,
                Segment.cons (afterRemoveUnreachableFullSsa_step0 runtime process x) (Segment.nil _),
                Or.inr ⟨rfl, rfl⟩, rfl, fun h0 => by cases h0⟩
            · rw [afterForwardParamsFullSsa_step1] at hstep
              cases hstep)

/-- Stage 4 (Block-merging family): lifts real `multiPass_merge_blocks_run`
(merges `Jump 1 []` + `Return [0]` into block 0 `Return [0]`, proved `≠`). -/
theorem multiPassMergeBlocksStage :
    ProductionOptStage (fun _ => True) afterForwardParamsFullSsa afterMergeBlocksFullSsa := by
  have _hrun := multiPass_merge_blocks_run
  exact ProductionOptStage.ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, afterForwardParamsFullSsa_exports_eq,
          afterMergeBlocksFullSsa_exports_eq]
      signatures := congrArg funSignatures
        (afterMergeBlocksFullSsa_funs_eq.trans afterForwardParamsFullSsa_funs_eq.symm)
      atoms := rfl }
    (fun {World} runtime _ _ call process {t s} _ ht hs => by
      obtain ⟨hptT, _, _, hlen⟩ := mpEntry_eq afterMergeBlocksFullSsa_exports_eq ht
      obtain ⟨hptS, _, _, _⟩ := mpEntry_eq afterForwardParamsFullSsa_exports_eq hs
      subst hptT; subst hptS
      cases hargs : call.args with
      | nil => simp [hargs] at hlen
      | cons x xs =>
        cases xs with
        | cons _ _ => simp [hargs] at hlen
        | nil =>
          exact refines_of_returns runtime
            (Or.inr ⟨_, afterForwardParamsFullSsa_step0 runtime process x,
              afterForwardParamsFullSsa_step1 runtime process x⟩)
            (Or.inl (afterMergeBlocksFullSsa_step0 runtime process x)))
    (StageProgress.ofCoreLowering afterMergeBlocks_lower (fun {World} runtime _ _ call process {t s} _ ht hs => by
      obtain ⟨hptT, _, _, hlen⟩ := mpEntry_eq afterMergeBlocksFullSsa_exports_eq ht
      obtain ⟨hptS, _, _, _⟩ := mpEntry_eq afterForwardParamsFullSsa_exports_eq hs
      subst hptT; subst hptS
      cases hargs : call.args with
      | nil => simp [hargs] at hlen
      | cons x xs =>
        cases xs with
        | cons _ _ => simp [hargs] at hlen
        | nil =>
          exact infinite_of_terminates runtime
            (Or.inl (afterMergeBlocksFullSsa_step0 runtime process x))))

private noncomputable def mpOfStepEqualityProgramPass (apply : FullSsa.Program → FullSsa.Program)
    (same : ∀ {World} (runtime : Runtime World) (program : FullSsa.Program) (state : State World),
      FullSsa.step runtime (apply program) state = FullSsa.step runtime program state)
    (sameExports : ∀ program, (apply program).exports = program.exports)
    (sameFuns : ∀ program, (apply program).funs = program.funs)
    (sameAtoms : ∀ program, (apply program).atomTable = program.atomTable)
    (sameLocal : ∀ {World} (program : FullSsa.Program) (s : State World),
      ssaLocalPoint (apply program) s = ssaLocalPoint program s) :
    ProgramPass :=
  (CertifiedPass.ofStepEquality apply same).toProgramPass sameExports sameFuns sameAtoms
    (fun runtime program => by
      have hStep : ssaLocalStep runtime (apply program) = ssaLocalStep runtime program := by
        funext s
        simp only [ssaLocalStep, scopedStep, same runtime program s]
        cases FullSsa.step runtime program s with
        | next tr s' =>
          have hAct : ActivationLocal (ssaLocalPoint (apply program)) s s' ↔
              ActivationLocal (ssaLocalPoint program) s s' := by
            simp only [ActivationLocal, sameLocal]
          by_cases h : ActivationLocal (ssaLocalPoint program) s s'
          · simp [hAct.mpr h, h]
          · simp [mt hAct.mp h, h]
        | done _ _ => rfl
        | blocked => rfl
        | stuck => rfl
      change QuietRunRefines (ssaLocalStep runtime (apply program)) (ssaLocalStep runtime program)
      rw [hStep]
      exact QuietRunRefines.refl _)
    (fun _ _ _ _ h => h)

noncomputable def mpFoldProgramPass : ProgramPass :=
  mpOfStepEqualityProgramPass foldIntegers foldIntegers_step
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun program s => by
      simp only [ssaLocalPoint, foldIntegers, Array.getElem?_map]
      cases (program.blocks s.currentModule)[s.frame.point.pc]? with
      | none => rfl
      | some b => cases b <;> rfl)

noncomputable def mpSelfCopyProgramPass : ProgramPass :=
  mpOfStepEqualityProgramPass eliminateSelfCopies eliminateSelfCopies_step
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun program s => by
      simp only [ssaLocalPoint, eliminateSelfCopies, Array.getElem?_map]
      cases (program.blocks s.currentModule)[s.frame.point.pc]? with
      | none => rfl
      | some b =>
        simp only [Option.map_some, Option.any_some]
        unfold eliminateSelfCopy
        split
        · split <;> rfl
        · rfl)

/-- Final target of the 5-family cross-pass pipeline. -/
noncomputable def multiPassTarget : FullSsa.Program :=
  eliminateSelfCopies (foldIntegers afterMergeBlocksFullSsa)

/-- 8-stage cross-family `ProductionPipeline` chaining ALL FIVE distinct families
of real Aeneas-extracted Rust passes evaluated in Lean via `cbv`:
1. `opt.escape.apply` (`ofEscapeApply`)
2. `opt.rewrite.remove_unreachable` (`ofRemoveUnreachableClosed`, 3 → 2 blocks, `≠`)
3. `opt.rewrite.forward_single_pred_params` (`ofForwardRewriteClosed`, param `1 → 0`, `≠`)
4. `opt.rewrite.merge_blocks` (`multiPass_merge_blocks_run`, `Jump 1 []` → `Return [0]`, `≠`)
5. `opt.fold.canon_cmps` (`ofCanonCmpsOnProjection`)
followed by `mpFoldProgramPass` and `mpSelfCopyProgramPass`. -/
theorem multiPassPipeline :
    ProductionPipeline (fun _ => True) concreteIdentityFullSsa multiPassTarget :=
  ProductionPipeline.cons bridgeToMultiPassStage
    (ProductionPipeline.cons
      (ProductionOptStage.ofEscapeApply (fun _ => True) multiPass_escape_run
        multiPassCoreSsa_lower multiPassCoreSsa_lower)
      (ProductionPipeline.cons multiPassRemoveUnreachableStage
        (ProductionPipeline.cons multiPassForwardParamsStage
          (ProductionPipeline.cons multiPassMergeBlocksStage
            (ProductionPipeline.cons
              (ProductionOptStage.ofCanonCmpsOnProjection (fun _ => True) multiPass_canon_cmps_run
                afterMergeBlocks_lower afterMergeBlocks_lower)
              (ProductionPipeline.cons (.ofProgramPass (fun _ => True) mpFoldProgramPass afterMergeBlocksFullSsa)
                (ProductionPipeline.cons (.ofProgramPass (fun _ => True) mpSelfCopyProgramPass _)
                  (ProductionPipeline.nil _))))))))

end BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass
