import BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth

namespace BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

emission_growth emit_constant const_atom_g trampoline exc_edge push_lit const_small read terminate fail_edge
  read_list_loop.body read_list_loop read_list lift_apply_or_make_fun lift_bs_segment lift_bs_segments_loop.body
  lift_bs_segments_loop lift_bs_segments lift_bs_create prim0 prim1 branch_on test lift_bs_get_binary_all lift_bs_match_command
  lift_bs_match_loop.body lift_bs_match_loop lift_bs_match lift_bitstring lift_data apply_hstack raise_error
  raise_tagged lift_exception read_f lift_float lift_fun_call lift_select_comparison lift_select_fallback_loop.body
  lift_select_fallback_loop lift_select_fallback lift_select lift_guard

end BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth
