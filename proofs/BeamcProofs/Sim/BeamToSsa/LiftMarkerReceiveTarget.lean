import BeamcProofs.Sim.BeamToSsa.LiftMarkerReceiveTargetLayout

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive

open Spec FullMachine BeamcCore.Opt BeamcCore.Lift
open BeamcProofs.Opt.Extracted

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

attribute [local cbv_opaque] targetStep target LiftSsaExt.Program.fetch
attribute [local cbv_eval] bind_no_results target_step_at_module target_fetch

section
attribute [local cbv_opaque] FullVal.exactEq
attribute [local cbv_eval] exact_match

theorem target_blocked (ref : EntityId) :
    Suspends targetStep (initial 0 (.ref ref) .blocked) 12 14 := by
  unfold Suspends
  refine ⟨?state, ?run, ?point, ?mailbox, ?finish, ?wake⟩
  case run =>
    rw [show 12 = 0 + 12 from rfl, target_waiting_prefix]
    conv_lhs => cbv
  case point => rfl
  case mailbox => rfl
  case finish => conv_lhs => cbv
  case wake =>
    intro first
    refine ⟨?awakened, ?resume, ?point, ?mailbox⟩
    case resume => conv_lhs => cbv
    case point => rfl
    case mailbox => rfl

theorem target_expiry (ref : EntityId) :
    Returns targetStep (initial 0 (.ref ref) .timedOut) 14 [.evYield] (.int 0) afterExpiry := by
  unfold Returns
  refine ⟨?state, ?run, ?mailbox, ?finish⟩
  case run =>
    rw [show 14 = 2 + 12 from rfl, target_waiting_prefix]
    conv_lhs => cbv
  case mailbox => rfl
  case finish => conv_lhs => cbv

theorem target_arrived_hit (ref : EntityId) (first : FullVal)
    (hit : first.exactEq (.int 7) = true) :
    Returns targetStep (initial 0 (.ref ref) (.arrived first)) 20
      [.evYield, .evRecv receiver first] first (afterRemoval first) := by
  unfold Returns
  refine ⟨?state, ?run, ?mailbox, ?finish⟩
  case run =>
    rw [show 20 = 8 + 12 from rfl, target_waiting_prefix]
    conv_lhs => cbv
    simp only [hit, ite_true]
    conv_lhs => cbv
    rfl
  case mailbox =>
    simp only [afterRemoval, hit, ite_true]
    rfl
  case finish => conv_lhs => cbv

theorem target_arrived_skip (ref : EntityId) (first : FullVal)
    (differs : first.exactEq (.int 7) = false) :
    Returns targetStep (initial 0 (.ref ref) (.arrived first)) 28
      [.evYield, .evRecv receiver (.int 7)] (.int 7) (afterRemoval first) := by
  unfold Returns
  refine ⟨?state, ?run, ?mailbox, ?finish⟩
  case run =>
    rw [show 28 = 16 + 12 from rfl, target_waiting_prefix]
    conv_lhs => cbv
    simp only [differs, Bool.false_eq_true, ite_false]
    conv_lhs => cbv
    rfl
  case mailbox =>
    simp only [afterRemoval, differs, Bool.false_eq_true, ite_false]
    rfl
  case finish => conv_lhs => cbv

theorem target_unmarked (input : FullVal) (notRef : referenceOf input = none)
    (scenario : Scenario) :
    Returns targetStep (initial 0 input scenario) 14 [.evRecv receiver (.int 7)]
      (.int 7) unmarkedRemoval := by
  unfold Returns
  refine ⟨?state, ?run, ?mailbox, ?finish⟩
  case run =>
    rw [show 14 = 7 + 7 from rfl, target_unmarked_prefix input notRef]
    conv_lhs => cbv
    rfl
  case mailbox => rfl
  case finish => conv_lhs => cbv

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive
