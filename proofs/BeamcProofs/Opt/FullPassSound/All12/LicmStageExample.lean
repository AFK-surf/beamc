import BeamcProofs.Opt.FullPassSound.All12.LicmStageFixture
import BeamcProofs.Opt.Extracted.LicmStage

namespace BeamcProofs.Opt.FullPassSound.Licm.ProductionExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open scoped OptimizerFixture.Evaluation

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 1000000

private theorem verified : ssa.verify.verify_code beforeFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem edges_fit {graph} (built : ssa.verify.build_segments beforeFn = ok graph) :
    graph.slist.val.length < 2 ^ 32 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs at built => cbv
    cases Result.ok_injective built
    change 2 < 2 ^ 32
    decide

private theorem read_source :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) input.functions 0#usize = ok beforeFn := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem build_graph : opt.cfg.build beforeFn = ok graph := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem find_loops : opt.cfg.natural_loops beforeFn graph = ok loops := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem header_value : UScalar.cast .Usize (1#u32) = 1#usize := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem copy_body : opt.util.BitSet.Insts.CoreCloneClone.clone body = ok body := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem select_candidates : scanCandidates input 0#usize facts graph body = ok candidates := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem reuse_preheader :
    opt.licm.preheader input 0#usize facts 1#usize body = ok (some 0#usize, input, facts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem move_candidates :
    moveCandidates beforeFn 0#usize body candidates = ok (afterFn, 1#u32) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private def round : HoistRound 0#usize input output facts facts :=
  { source := beforeFn
    graph := graph
    loops := loops
    loopIndex := 0#usize
    rawHeader := 1#u32
    originalBody := body
    body := body
    header := 1#usize
    preheader := 0#usize
    candidates := candidates
    prepared := input
    original := beforeFn
    result := afterFn
    count := 1#u32
    sourceRead := read_source
    built := build_graph
    natural := find_loops
    headerAt := rfl
    headerValue := header_value
    bodyAt := rfl
    copied := copy_body
    selected := select_candidates
    hasCandidates := rfl
    prepare := reuse_preheader
    functionAt := rfl
    move := move_candidates
    output := by congr 1 }

private theorem round_domain : HoistRoundDomain round := by
  refine ⟨verified, ?_, ?_, ?_, fun _ => edges_fit, ?_, ?_, ?_⟩
  · change 2 < 2 ^ 32
    decide
  · change 2 < 2 ^ 32
    decide
  · change 2 < 2 ^ 32
    decide
  · change 0 < 2
    decide
  · change 2 ≤ opt.cfg.NONE.val
    have sentinel : opt.cfg.NONE.val = 4294967295 := by
      unfold opt.cfg.NONE core.num.U32.MAX
      rfl
    rw [sentinel]
    decide
  · change 2 ≤ 2 ^ 32
    decide

private theorem round_constants : ConstantCandidates round := by
  intro pos member block instruction atRow atInstruction
  have samePosition : pos = (1#u32, 1#u32) := List.mem_singleton.mp member
  subst pos
  have row : loopRow [.RedsCheck 1#u32, deadConstant] (by scalar_tac) = block :=
    Option.some.inj atRow
  rw [← row] at atInstruction
  have eq : deadConstant = instruction := Option.some.inj atInstruction
  exact eq ▸ .small 1#u32 41#i64

private def external : Exports := fun _ _ _ => .undefined

private theorem lower_input : ∃ source, CoreToFullSsa.program (funIndex := none) input external = some source := by
  exact ⟨_, by conv_lhs => cbv⟩

theorem constant_hoist_stage (contract : ProgramPassContract) :
    ∃ (source target : Program) (relocated : Exports),
      CoreToFullSsa.program (funIndex := none) input external = some source ∧
      CoreToFullSsa.program (funIndex := none) output relocated = some target ∧
      ProductionOptStage contract source target := by
  obtain ⟨source, lowered⟩ := lower_input
  have checked : StaticHoistRounds 0#usize input facts (.hoist .start round) :=
    .hoist .start round round_domain round_constants
  obtain ⟨relocated, target, _, targetLowered, stage⟩ := ProductionOptStage.ofLicmVerified
    (contract := contract) hoists_constant lowered (by intro _ _ _ _ impossible; cases impossible) checked
  exact ⟨source, target, relocated, lowered, targetLowered, stage⟩

end BeamcProofs.Opt.FullPassSound.Licm.ProductionExample
