import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftGuard

/-!
What the reference front end makes of a combined bit match (`bs_match`, opcode 182): the context
snapshot `move Context → 2048` followed by one piece per decoded command
(`Frontend.lowerInstruction`), and nothing from the other source decoders (`LiftGuard.lowerSource`).
-/

set_option maxHeartbeats 2000000

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std beamc_core beam
open Spec FullMachine

open private MatchCommand from BeamcProofs.Frontend.DecodeInstructions
open private matchCommands from BeamcProofs.Frontend.DecodeInstructions
open private lowerMatchCommand from BeamcProofs.Frontend.DecodeInstructions
open private lowerSingle from BeamcProofs.Frontend.DecodeInstructions
open private lowerComparison from BeamcProofs.Frontend.DecodeInstructions
open private lowerBits from BeamcProofs.Frontend.DecodeInstructions
open private lowerStructured from BeamcProofs.Frontend.DecodeInstructions
open private lowerFloat from BeamcProofs.Frontend.DecodeInstructions
open private lowerBitsExtra from BeamcProofs.Frontend.DecodeInstructions
open private lowerRecords from BeamcProofs.Frontend.DecodeInstructions
open private lowerFrameAndTypes from BeamcProofs.Frontend.DecodeInstructions
open private comparison from BeamcProofs.Frontend.DecodeInstructions
open private floatOp from BeamcProofs.Frontend.DecodeInstructions

/-- The reference front end's decoded `bs_match` command (`Frontend.MatchCommand`). -/
abbrev BsMatchCommand := MatchCommand

/-- The reference front end's `bs_match` command decoder (`Frontend.matchCommands`). -/
abbrev bsMatchCommands (m : BeamModule) (args : List BeamArg) : Option (List BsMatchCommand) :=
  matchCommands m args

/-- The piece the reference front end lowers one `bs_match` command to (`Frontend.lowerMatchCommand`):
it reads the context snapshot in slot 2048 and fails to `fail`, if any, on a failed test. -/
abbrev bsMatchPiece (ctx : Context) (fail : Option Nat) (command : BsMatchCommand) :
    Option FullBeam.Instr :=
  lowerMatchCommand ctx fail command

/-- **The `bs_match` lowering.** A lowered opcode 182 has exactly the operands
`[Fail, Context, {list, Commands}]`; its lowering is the snapshot `move Context → 2048` followed by
the lowered commands. -/
theorem lowerInstruction_bsMatch {ctx : Context} {pc : Nat} {ins : BeamInstr}
    {lowered : List FullBeam.Instr} (op : ins.opcode.val = 182)
    (run : lowerInstruction ctx pc ins = some lowered) :
    ∃ (failArg contextArg : BeamArg) (list : alloc.vec.Vec BeamArg) (fail : Option Nat)
      (src : FullBeam.Src) (commands : List BsMatchCommand) (rest : List FullBeam.Instr),
      ins.args.val = [failArg, contextArg, .List list] ∧ ctx.failTarget failArg = some fail ∧
      ctx.src contextArg = some src ∧ bsMatchCommands ctx.module list.val = some commands ∧
      commands.mapM (bsMatchPiece ctx fail) = some rest ∧
      lowered = .exec .move [src] [2048] :: rest := by
  unfold lowerInstruction at run
  rw [op] at run
  -- Every reference pattern has at most nine operands, so ten concrete heads decide each match.
  rcases args : ins.args.val with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ |
    ⟨a9, _ | ⟨a10, more⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals rw [args] at run
  all_goals first
    | (simp [lowerSingle, lowerComparison, lowerBits, lowerStructured, lowerFloat, lowerBitsExtra, lowerRecords, lowerFrameAndTypes, comparison, floatOp] at run; done)
    | skip
  -- three operands
  cases a3 with
  | List list =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
    obtain ⟨fail, failed, src, source, commands, decoded, rest, piecesRun, rfl⟩ := run
    exact ⟨a1, a2, list, fail, src, commands, rest, rfl, failed, source, decoded, piecesRun, rfl⟩
  | _ => simp [lowerSingle, lowerComparison, lowerBits, lowerStructured, lowerFloat, lowerBitsExtra, lowerRecords, lowerFrameAndTypes, comparison, floatOp] at run

/-- An empty `bs_match` command list decodes to no commands. -/
theorem bsMatchCommands_nil (m : BeamModule) : bsMatchCommands m [] = some [] := by
  simp [bsMatchCommands, matchCommands]

end BeamcProofs.Frontend

namespace BeamcProofs.Sim.BeamToSsa.LiftGuard

open Aeneas Aeneas.Std beamc_core

open private decodeTypeGuardKind from BeamcProofs.Sim.BeamToSsa.LiftGuard

/-- **The `bs_match` pieces.** A lowered opcode 182 comes from `Frontend.lowerInstruction` (no other
source decoder takes it): its pieces are the reference lowering. -/
theorem lowerSource_bsMatch {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {pieces : List SourceInstruction} (op : ins.opcode.val = 182)
    (run : lowerSource ctx pc ins = some pieces) :
    ∃ lowered, Frontend.lowerInstruction ctx pc ins = some lowered ∧
      pieces = lowered.map SourceInstruction.reference := by
  unfold lowerSource at run
  cases lowering : Frontend.lowerInstruction ctx pc ins with
  | some lowered =>
    rw [lowering] at run
    exact ⟨lowered, rfl, (Option.some.inj run).symm⟩
  | none =>
    rw [lowering] at run
    simp [decodeTypeGuard, decodeTypeGuardKind, decodeData, decodeSelect, decodeRaise, decodeTrim, op] at run

end BeamcProofs.Sim.BeamToSsa.LiftGuard
