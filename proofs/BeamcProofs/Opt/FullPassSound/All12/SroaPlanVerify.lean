import BeamcProofs.Opt.FullPassSound.All12.SroaPlanReplay

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace BeamcProofs.Opt.FullPassSound.SroaPlanExample

open scoped BeamcProofs.Opt.FullPassSound.SroaPlanExample
open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.Extracted

theorem checked_input : opt.wf.check_program input = ok (.Ok ()) := by
  replay_sroa_example

theorem source_code_verified : ssa.verify.verify_code sourceFunction = ok 0#u8 := by
  replay_sroa_example

theorem source_segments : ∃ graph, ssa.verify.build_segments sourceFunction = ok graph ∧ graph.slist.val.length < 2 ^ 32 := by
  let graph : ssa.verify.SegGraph :=
    ⟨vec [0#u32], vec [0#u32, 3#u32], vec [0#u32, 0#u32, 0#u32],
      vec [0#u32, 0#u32], vec [], vec [0#u32, 0#u32], vec []⟩
  refine ⟨graph, ?_, ?_⟩
  · dsimp only [graph]
    replay_sroa_example
  · decide


end BeamcProofs.Opt.FullPassSound.SroaPlanExample
