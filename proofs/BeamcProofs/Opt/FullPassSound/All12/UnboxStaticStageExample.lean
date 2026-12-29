import BeamcProofs.Opt.Extracted.UnboxStaticReplay
import BeamcProofs.Opt.FullPassSound.All12.UnboxStaticRunExample
import BeamcProofs.Opt.FullPassSound.All12.UnboxStaticVerifyExample
import BeamcProofs.Opt.FullPassSound.All12.CheckedFactsGround

namespace BeamcProofs.Opt.FullPassSound.UnboxStaticExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa Extracted UnboxScalar Fold
open Gvn (instructionCount verifierBlockDefinitions verifierDestinations)
open Unbox (noExternal)
open scoped OptimizerFixture.Evaluation

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 1000000

private theorem source_edges :
    ∀ graph, ssa.verify.build_segments intPhiFn = ok graph → graph.slist.val.length < 2 ^ 32 := by
  apply CheckedFactsGround.verifySegments_fit_of_len_eval (n := 1)
  · rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
  · decide

private theorem index_bounds : FactReadScope.IndexBounds intPhiProg := by
  constructor
  · change 1 ≤ UScalar.max .U32
    rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq]
    decide
  · intro f member
    have same : f = intPhiFn := by simpa [intPhiProg] using member
    rw [same]
    change 1 < 2 ^ 32
    decide
  · intro f member
    have same : f = intPhiFn := by simpa [intPhiProg] using member
    rw [same]
    apply CheckedFactsGround.segmentEdgesFit_of_len_eval (n := 1)
    · rcases System.Platform.numBits_eq with bits | bits
      all_goals
        conv_lhs => cbv
    · decide

private theorem only_literal {row column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (atRow : intPhiFn.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? = some instruction) :
    instruction = .ConstSmall 0#u32 3#i64 := by
  have member : block ∈ [intPhiBlk0, intPhiBlk1] := List.mem_of_getElem? atRow
  have present := List.mem_of_getElem? atInstruction
  rcases List.mem_cons.mp member with atEntry | atReturn
  · simpa [atEntry, intPhiBlk0] using present
  · have atReturn := List.mem_singleton.mp atReturn
    simp [atReturn, intPhiBlk1] at present

private theorem static_replay : StaticReplayProgram intPhiProg where
  functions := by
    intro fi f stored
    have same : f = intPhiFn := by
      have member := List.mem_of_getElem? stored
      simpa [intPhiProg] using member
    subst f
    refine ⟨before_verified, source_edges, ?_, ?_, ?_, ?_, ?_⟩
    · intro row column block dst n atRow atInstruction
      have shape := only_literal atRow atInstruction
      cases shape
      exact .inl rfl
    · intro row column block dst lhs rhs op exit atRow atInstruction
      have shape := only_literal atRow atInstruction
      cases op <;> cases shape
    · intro row column block dst elements needsCheck atRow atInstruction
      cases only_literal atRow atInstruction
    · intro row column block dsts args intrinsic modAtom funAtom fail atRow atInstruction
      cases only_literal atRow atInstruction
    · intro row column block dsts args fail atRow atInstruction
      cases only_literal atRow atInstruction
  literalFits := by
    intro id elements stored
    have member := List.mem_of_getElem? stored
    simp [intPhiProg] at member

private theorem no_bit_or_fix : NoBitOrFix intPhiFn initialFacts 0#usize := by
  constructor
  · intro block value atEntry member
    have same : block = intPhiBlk0 := Option.some.inj atEntry.symm
    simp [same, intPhiBlk0] at member
  · intro block atBlock instruction atInstruction dsts op args fail primitive
    obtain ⟨row, atRow⟩ := List.mem_iff_getElem?.mp atBlock
    obtain ⟨column, atInstruction⟩ := List.mem_iff_getElem?.mp atInstruction
    rw [only_literal atRow atInstruction] at primitive
    cases primitive

private theorem initial_layout : VerifiedLayout intPhiProg 0#usize intPhiFn noExternal where
  entryArity := fun block => intPhi_wf.entryParamLenEq _ block rfl
  exportArity := fun _ _ _ _ named index => intPhi_wf.exportArityFi _ _ _ _ named index _ rfl
  externalOutside := intPhi_wf.externalNoMod _ rfl
  valTypesBound := intPhi_wf.valTypesBound _ rfl
  definitionsUnique := intPhi_wf.defsUnique _ rfl
  instructionsFit := by change 1 < 2 ^ 32; decide

private theorem updated_layout : VerifiedLayout intPhiTargetProg 0#usize intPhiTargetFn noExternal where
  entryArity := by
    intro block stored
    have same : block = intPhiTargetBlk0 := Option.some.inj stored.symm
    rw [same]
    rfl
  exportArity := by
    intro m n arity id exported index
    rw [CoreToFullSsa.programLink_exportId] at exported
    simp [intPhiTargetProg, intPhiProg] at exported
    exact exported.2.2.1
  externalOutside := fun _ _ _ found => by cases found
  valTypesBound := by change 4 < 2 ^ 31; decide
  definitionsUnique := by
    simp [intPhiTargetFn, intPhiTargetBlk0, intPhiTargetBlk1, verifierBlockDefinitions, verifierDestinations]
  instructionsFit := by change 3 < 2 ^ 32; decide

theorem unbox_phi_stage (contract : ProgramPassContract) :
    ProductionOptStage contract intPhiSource intPhiTarget := by
  apply ProductionOptStage.ofUnboxStaticReplay (contract := contract) unboxes_phi rfl integer_run rfl
    conversion_run sqrt_run truncation_run intPhi_source_proj intPhi_target_proj intPhi_target_proj
    initial_layout updated_layout after_verified ?_ index_bounds program_verified checked_facts
    (FoldExternalEntries.of_builtin_or_missing (fun _ _ _ => .inr rfl)) static_replay no_bit_or_fix
    (Fold.ContractCalleesNotApply.of_arity fun _ member => by
      cases List.mem_singleton.mp member
      constructor <;> simp)
    (fun _ _ _ _ h => by cases h)
    (fun stages hcmp hcf => by
      have hf := stages.floatRun
      rw [hcmp, hcf] at hf
      have hfl : stages.floated = intPhiTargetProg :=
        congrArg (fun x => x.2.1) (Result.ok_injective (hf.symm.trans float_run))
      have hfn : stages.floatedFn = intPhiTargetFn :=
        Option.some.inj ((hfl ▸ stages.floatedAt).symm.trans rfl)
      have hfin : stages.finalFn = intPhiTargetFn := by
        have h0 := congrArg (fun p : ssa.SsaProgram => p.functions.val[0]?) stages.outEq
        have hlt : 0 < stages.floated.functions.val.length := (List.getElem?_eq_some_iff.mp stages.floatedAt).1
        simp only [alloc.vec.Vec.set_val_eq] at h0
        change some intPhiTargetFn = (stages.floated.functions.val.set 0 stages.finalFn)[0]? at h0
        rw [List.getElem?_set_self hlt] at h0
        exact Option.some.inj h0.symm
      exact ⟨intPhiTarget, hfl.symm ▸ intPhi_target_proj,
        by rw [hfn, hfin]; exact TrivialPhis.StaticSteps.refl _ _⟩)
  intro i fn stored
  cases i with
  | zero =>
    have same : fn = intPhiTargetFn := Option.some.inj stored.symm
    rw [same]
    rfl
  | succ i => simp [intPhiTargetProg] at stored

end BeamcProofs.Opt.FullPassSound.UnboxStaticExample
