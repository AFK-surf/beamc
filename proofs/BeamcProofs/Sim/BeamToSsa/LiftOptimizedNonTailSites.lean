import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailTarget
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailFixture
import BeamcProofs.Sim.BeamToSsa.LiftFrameAdvance
import BeamcProofs.Sim.BeamToSsa.LiftEchoFixtureRows

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open ProgramSimulation (Reachable)
open LiftGuard LiftMixed LiftOptimized LiftReverse LiftReachableFrames
open LiftOptimizedEcho.Fixture (vec echoRawBefore echoRawEntry echoEntrySuccessors)
open LiftOptimizedEcho.Fixture.NonTailSum
open LiftOptimizedNonTailNative (value argument result)
open LiftOptimizedNonTailStages (before pathState)
open BeamcCore.Lift.ssa.lift (FnLift)

def context : Frontend.Context :=
  (Frontend.moduleContext link beamModule []).get (by with_unfolding_all rfl)

def visited : alloc.vec.Vec U32 := vec [0#u32, ssa.verify.NONE, 1#u32]

theorem reachable_body (isCaller : Bool) : LiftReachability.Reachable (rawRows isCaller) 2 :=
  .edge .entry ⟨echoRawEntry, vec [2#u32], 2#u32, rfl, echoEntrySuccessors, by simp [vec], rfl⟩

theorem visited_rows (isCaller : Bool) (i : Nat) :
    BeamcProofs.Ssa.marked visited.val i ↔ LiftReachability.Reachable (rawRows isCaller) i := by
  have bounds : ∀ i, LiftReachability.Reachable (rawRows isCaller) i ↔ i = 0 ∨ i = 2 := by
    intro i
    constructor
    · intro reached
      induction reached with
      | entry => exact .inl rfl
      | @edge origin target _ edge ih =>
        obtain ⟨row, successors, id, found, computed, member, valueAt⟩ := edge
        rcases ih with rfl | rfl
        · change some echoRawEntry = some row at found
          obtain rfl := Option.some.inj found.symm
          rw [echoEntrySuccessors] at computed
          obtain rfl := Result.ok_injective computed.symm
          change id ∈ [2#u32] at member
          obtain rfl := List.mem_singleton.mp member
          exact .inr valueAt.symm
        · change some (original isCaller) = some row at found
          obtain rfl := Option.some.inj found.symm
          rw [body_successors] at computed
          obtain rfl := Result.ok_injective computed.symm
          change id ∈ [] at member
          cases member
    · rintro (rfl | rfl)
      · exact .entry
      · exact reachable_body isCaller
  rw [bounds]
  rcases i with _ | _ | _ | i
  · change 0#u32 ≠ ssa.verify.NONE ↔ _
    with_unfolding_all decide
  · change ssa.verify.NONE ≠ ssa.verify.NONE ↔ _
    simp
  · change 1#u32 ≠ ssa.verify.NONE ↔ _
    with_unfolding_all decide
  · simp [BeamcProofs.Ssa.marked, BeamcProofs.Ssa.slot, visited, vec]

theorem caller_registers (prep : Prepared) (site : CallerSite) :
    LiftFrame.RegistersAgree (site.cursor (input prep)) caller.blocks.val[0].params.val
      (callerBeamFrame site).regs (callerSsaFrame site).regs := by
  cases site
  all_goals
    constructor
    · intro i inside id bound
      change i < 3 at inside
      interval_cases i <;> cases bound
      with_unfolding_all rfl
    · intro i inside id bound
      change i < 1 at inside
      obtain rfl : i = 0 := by omega
      first | (solve | cases bound) | (cases bound; with_unfolding_all rfl)

theorem caller_within (site : CallerSite) : site.index < 10#usize := by
  cases site <;> decide

theorem caller_sized (prep : Prepared) (site : CallerSite) : LiftFrame.RegistersSized (site.cursor (input prep)) := by
  cases site <;> exact ⟨rfl, by change 4 ≤ U32.max; scalar_tac⟩

/-- The body block's registers follow from the function entry through the
production edge into the block. -/
theorem allocate_registers (prep : Prepared) :
    LiftFrame.RegistersAgree (CallerSite.allocate.cursor (input prep)) caller.blocks.val[0].params.val
      (callerBeamFrame .allocate).regs (callerSsaFrame .allocate).regs :=
  (callerLift prep).entry_registers (state := callerEntry (input prep)) (target := initialRegs value)
    ⟨fun i inside id bound => by change i < 3 at inside; interval_cases i <;> cases bound; rfl,
      fun i inside id bound => by obtain rfl : i = 0 := (by change i < 1 at inside; omega); cases bound⟩
    rfl (caller_entry_edge prep) (caller_info_schedule prep) (caller_body_started prep) rfl rfl rfl
    (edge_entry_writes (params := [1#u32]) (args := [0#u32]) (values := [(2, value)]) (by decide) rfl rfl)

/-- The first body bytecode is placed from the actual emission schedule. -/
noncomputable def allocate_placement (prep : Prepared) :
    FramePlacement (core prep.plan.ctx.atoms.names) (callerBeamFrame .allocate) (callerSsaFrame .allocate) where
    fn := caller
    lifted := callerLift prep
    context := context
    block := 1#usize
    bytecode := CallerSite.allocate.index
    state := CallerSite.allocate.cursor (input prep)
    base := 0
    offset := 0
    current := 2#u32
    dense := 1#u32
    original := original true
    prefixRow := CallerSite.allocate.prefixRow
    row := caller.blocks.val[1]
    entry := caller.blocks.val[0]
    visited := visited
    sameModule := by with_unfolding_all rfl
    sourcePc := by with_unfolding_all rfl
    emission := caller_start prep
    active := rfl
    prefixAt := rfl
    originalAt := rfl
    reachable := reachable_body true
    visitedWidth := rfl
    visitedRows := visited_rows true
    rank := by with_unfolding_all rfl
    sourceMod := rfl
    functionMod := by with_unfolding_all rfl
    linked := by with_unfolding_all rfl
    rowAt := rfl
    entryAt := rfl
    instructionPrefix := List.nil_prefix
    widthLower := by decide
    widthUpper := by decide
    offsetEq := rfl
    targetPc := by with_unfolding_all rfl
    registers := allocate_registers prep
    registerWidth := caller_sized prep .allocate
    handlers := ⟨.nil, rfl, rfl⟩

noncomputable def save_placement (prep : Prepared) :
    FramePlacement (core prep.plan.ctx.atoms.names) (callerBeamFrame .save) (callerSsaFrame .save) :=
  (allocate_placement prep).advance (next := CallerSite.save.index) (nextRow := CallerSite.save.prefixRow) rfl
    (caller_within .allocate) (caller_dispatch prep .allocate) rfl rfl rfl (by with_unfolding_all rfl) rfl rfl
    (caller_registers prep .save) (caller_sized prep .save) ⟨.nil, rfl, rfl⟩

noncomputable def argument_placement (prep : Prepared) :
    FramePlacement (core prep.plan.ctx.atoms.names) (callerBeamFrame .argument) (callerSsaFrame .argument) :=
  (save_placement prep).advance (next := CallerSite.argument.index) (nextRow := CallerSite.argument.prefixRow) rfl
    (caller_within .save) (caller_dispatch prep .save) rfl rfl rfl (by with_unfolding_all rfl) rfl rfl
    (caller_registers prep .argument) (caller_sized prep .argument) ⟨.nil, rfl, rfl⟩

noncomputable def call_placement (prep : Prepared) :
    FramePlacement (core prep.plan.ctx.atoms.names) (callerBeamFrame .call) (callerSsaFrame .call) :=
  (argument_placement prep).advance (next := CallerSite.call.index) (nextRow := CallerSite.call.prefixRow) rfl
    (caller_within .argument) (caller_dispatch prep .argument) rfl rfl rfl (by with_unfolding_all rfl) rfl rfl
    (caller_registers prep .call) (caller_sized prep .call) ⟨.nil, rfl, rfl⟩

noncomputable def combine_placement (prep : Prepared) :
    FramePlacement (core prep.plan.ctx.atoms.names) (callerBeamFrame .combine) (callerSsaFrame .combine) :=
  (call_placement prep).advance (next := CallerSite.combine.index) (nextRow := CallerSite.combine.prefixRow) rfl
    (caller_within .call) (caller_dispatch prep .call) rfl rfl rfl (by with_unfolding_all rfl) rfl rfl
    (caller_registers prep .combine) (caller_sized prep .combine) ⟨.nil, rfl, rfl⟩

noncomputable def deallocate_placement (prep : Prepared) :
    FramePlacement (core prep.plan.ctx.atoms.names) (callerBeamFrame .deallocate) (callerSsaFrame .deallocate) :=
  (combine_placement prep).advance (next := CallerSite.deallocate.index) (nextRow := CallerSite.deallocate.prefixRow) rfl
    (caller_within .combine) (caller_dispatch prep .combine) rfl rfl rfl (by with_unfolding_all rfl) rfl rfl
    (caller_registers prep .deallocate) (caller_sized prep .deallocate) ⟨.nil, rfl, rfl⟩

noncomputable def returning_placement (prep : Prepared) :
    FramePlacement (core prep.plan.ctx.atoms.names) (callerBeamFrame .returning) (callerSsaFrame .returning) :=
  (deallocate_placement prep).advance (next := CallerSite.returning.index) (nextRow := CallerSite.returning.prefixRow) rfl
    (caller_within .deallocate) (caller_dispatch prep .deallocate) rfl rfl rfl (by with_unfolding_all rfl) rfl rfl
    (caller_registers prep .returning) (caller_sized prep .returning) ⟨.nil, rfl, rfl⟩

/-- Each later body bytecode is placed as the successor of the previous one. -/
noncomputable def caller_placement (prep : Prepared) : (site : CallerSite) →
    FramePlacement (core prep.plan.ctx.atoms.names) (callerBeamFrame site) (callerSsaFrame site)
  | .allocate => allocate_placement prep | .save => save_placement prep | .argument => argument_placement prep
  | .call => call_placement prep | .combine => combine_placement prep
  | .deallocate => deallocate_placement prep | .returning => returning_placement prep

theorem caller_bytecode (prep : Prepared) (site : CallerSite) :
    (caller_placement prep site).lifted.input.m = beamModule := by
  cases site <;> rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail
