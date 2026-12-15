import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftRelocBitLoops
import BeamcProofs.Sim.BeamToSsa.LiftMixed

/-!
What the production lifter does at a combined bit match (`bs_match`, opcode 182): the dispatch
runs `lift_bs_match` and skips nothing; `lift_bs_match` reads the fail label, the match context
and the command list, then runs `lift_bs_match_command` from command 0 until the cursor passes
the end of the list (`BsMatchCommands`).
-/

set_option maxHeartbeats 1000000

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open private LiftLiteral.bitLoop from BeamcProofs.Sim.BeamToSsa.LiftRelocBitLoops
open private LiftLiteral.bit_loop_dispatch_parts from BeamcProofs.Sim.BeamToSsa.LiftRelocBitLoops
open private LiftLiteral.matchBitstring from BeamcProofs.Sim.BeamToSsa.LiftRelocBitLoops
open private LiftLiteral.match_bitstring_eq from BeamcProofs.Sim.BeamToSsa.LiftRelocBitLoops
open private LiftLiteral.matchLoopBody from BeamcProofs.Sim.BeamToSsa.LiftRelocBitLoops
open private LiftLiteral.match_loop_step from BeamcProofs.Sim.BeamToSsa.LiftRelocBitLoops
open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result ControlFlow
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open LiftLiteral (continueLift lift_continue_success)

namespace BsMatchCommands

variable {input : LiftInput} {commands : Slice beam.BeamArg} {context : ssa.ValId} {fail : U32}
  {index : Usize}

/-- One more command at the end of a chain. -/
theorem snoc {first last : FnLift × Usize} {count : Nat} {next : FnLift} {k' : Usize}
    (chain : BsMatchCommands input commands context fail index first count last)
    (inside : last.2.val < commands.val.length)
    (step : FnLift.lift_bs_match_command last.1 input commands last.2 context fail index = ok (.Ok k', next)) :
    BsMatchCommands input commands context fail index first (count + 1) (next, k') := by
  induction chain with
  | nil cursor => exact .cons inside step (.nil _)
  | cons inside' step' _ ih => exact .cons inside' step' (ih inside step)

end BsMatchCommands

/-- **The `bs_match` dispatch.** A successful production dispatch of opcode 182 is a successful
`lift_bs_match` and skips no following bytecode. -/
theorem bs_match_dispatch {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 182#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ FnLift.lift_bs_match state input index = ok (.Ok (), after) := by
  obtain ⟨emitted, width⟩ := LiftLiteral.bit_loop_dispatch_parts (create := false) found
    (by simpa [LiftLiteral.bitLoopOpcode] using opcode) run
  exact ⟨width, by simpa [LiftLiteral.bitLoop] using emitted⟩

/-- **The parts of a successful `lift_bs_match`.** It decodes the fail label and the command
list, reads the match context once (`FnLift.read`), and runs the command loop from command 0 to a
cursor at or past the end of the list. -/
theorem bs_match_parts {state after : FnLift} {input : LiftInput} {index : Usize} {ins : beam.BeamInstr}
    (found : input.m.code.val[index.val]? = some ins)
    (run : FnLift.lift_bs_match state input index = ok (.Ok (), after)) :
    ∃ (failArg contextArg commandsArg : beam.BeamArg) (fail : U32) (commands : Slice beam.BeamArg)
      (context : ssa.ValId) (afterRead : FnLift) (count : Nat) (k : Usize),
      ins.args.val[0]? = some failArg ∧ ins.args.val[1]? = some contextArg ∧
      ins.args.val[2]? = some commandsArg ∧
      BeamcCore.Lift.ssa.lift.label_of failArg = ok fail ∧
      BeamcCore.Lift.ssa.lift.list_of commandsArg = ok commands ∧
      FnLift.read state input contextArg index = ok (.Ok context, afterRead) ∧
      BsMatchCommands input commands context fail index (afterRead, 0#usize) count (after, k) ∧
      commands.val.length ≤ k.val := by
  rw [LiftLiteral.match_bitstring_eq] at run
  unfold LiftLiteral.matchBitstring at run
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  rw [indexed, bind_ok] at run
  obtain ⟨failArg, failAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨fail, failRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨contextArg, contextAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨context, afterRead, readRun, run⟩ := lift_continue_success run
  obtain ⟨commandsArg, commandsAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨commands, listRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside0, value0⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ failAt
  obtain ⟨inside1, value1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ contextAt
  obtain ⟨inside2, value2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ commandsAt
  let Inv (cursor : FnLift × Usize) : Prop :=
    ∃ count, BsMatchCommands input commands context fail index (afterRead, 0#usize) count cursor
  let Post (out : core.result.Result Unit CompileError × FnLift) : Prop :=
    out.1 = .Ok () → ∃ count k, BsMatchCommands input commands context fail index (afterRead, 0#usize) count
      (out.2, k) ∧ commands.val.length ≤ k.val
  have loopPost := BeamcProofs.Opt.Escape.loop_success
    (LiftLiteral.matchLoopBody input commands context fail index) Inv Post ?_ ?_ (afterRead, 0#usize) (.Ok (), after)
    ⟨0, .nil _⟩ run
  · obtain ⟨count, k, chain, past⟩ := loopPost rfl
    refine ⟨failArg, contextArg, commandsArg, fail, commands, context, afterRead, count, k, ?_, ?_, ?_,
      failRun, listRun, readRun, chain, past⟩
    · have h : ins.args.val[(0#usize).val]? = some failArg := by rw [List.getElem?_eq_getElem inside0, value0]
      exact h
    · have h : ins.args.val[(1#usize).val]? = some contextArg := by rw [List.getElem?_eq_getElem inside1, value1]
      exact h
    · have h : ins.args.val[(2#usize).val]? = some commandsArg := by rw [List.getElem?_eq_getElem inside2, value2]
      exact h
  · rintro ⟨st, k⟩ next ⟨count, chain⟩ step
    by_cases inside : k < commands.len
    · rcases LiftLiteral.match_loop_step inside step with ⟨out, k', ran, flow⟩ | ⟨_, _, bad⟩
      · obtain rfl := (ControlFlow.cont.inj flow).symm
        have inside' : k.val < commands.val.length := by simpa [Slice.len] using inside
        exact ⟨count + 1, chain.snoc inside' ran⟩
      · cases bad
    · simp only [LiftLiteral.matchLoopBody, FnLift.lift_bs_match_loop.body, ite_eq_right inside] at step
      cases Result.ok_injective step
  · rintro ⟨st, k⟩ out ⟨count, chain⟩ step success
    by_cases inside : k < commands.len
    · rcases LiftLiteral.match_loop_step inside step with ⟨_, _, _, bad⟩ | ⟨_, _, flow⟩
      · cases bad
      · obtain rfl := (ControlFlow.done.inj flow).symm
        cases success
    · simp only [LiftLiteral.matchLoopBody, FnLift.lift_bs_match_loop.body, ite_eq_right inside] at step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      refine ⟨count, k, chain, ?_⟩
      have : ¬ k.val < commands.val.length := by simpa [Slice.len] using inside
      omega

end BeamcProofs.Sim.BeamToSsa.LiftMixed
