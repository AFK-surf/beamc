import BeamcProofs.Top.LiftB0Frame
import BeamcProofs.Top.LiftEdgeLabelLanding
import BeamcProofs.Top.LiftFloatFamilySites
import BeamcProofs.Top.LiftLabelJump
import BeamcProofs.Top.LiftLineSite
import BeamcProofs.Top.LiftOpcodeOrigin
import BeamcProofs.Top.LiftOpcodeStops

/-! # The jumps (G4 and G5 `jump`)

A source instruction of the family is a `jump`: the lowering of `jump` (61) itself, of a bytecode the reference machine
steps over (`LiftOpcodeOrigin.jumpOpcodes`: labels, line information, `allocate`, `deallocate`, ...), or the second
piece of `loop_rec_end` (24). The pair stands at one of four places (`StatesAgree.active`):

* a placement: `placed_jump_site`, by the opcode;
* a handler's label with the exception still caught (`PendingLanding`): the source steps to its `try_case` or
  `catch_end`, the target stays (`ContinuingSite.landingLabel`);
* a label before the target's first bytecode (`PendingBlockLabel`): the target stays (`ContinuingSite.blockLabel`);
* the second piece of a `loop_rec_end`: `LiftLabelJump.recv_end_site`.

A jump never ends a run.
-/

namespace BeamcProofs.Top.LiftJumpFamily

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftCleanEntry (caughtInv_reachable)
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftFloatFamilySites (float_lowered)
open BeamcProofs.Top.LiftOpcodeOrigin (jumpOpcodes lowered_origin)
open BeamcProofs.Top.LiftOpcodeStops

open private lowerSingle from BeamcProofs.Frontend.DecodeInstructions

set_option maxHeartbeats 2000000

/-! ## The decoded instruction -/

/-- How one bytecode instruction lowers to a `jump`: it steps over itself, or it is `jump Label`. -/
theorem single_jump {ctx : Frontend.Context} {pc op target : Nat} {args : List beam.BeamArg} (listed : op ∈ jumpOpcodes)
    (single : lowerSingle ctx pc op args = some (.jump target)) :
    (op ≠ 61 ∧ target = pc + 1) ∨
      (op = 61 ∧ ∃ l, args = [.Label l] ∧ ctx.jumpTarget (.Label l) = some target) := by
  simp only [jumpOpcodes, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inr.inl =>
    refine .inr ⟨rfl, ?_⟩
    simp only [lowerSingle] at single
    split at single
    · rename_i label
      obtain ⟨pc', found, same⟩ := Option.bind_eq_some_iff.mp single
      obtain rfl := FullBeam.Instr.jump.inj (Option.some.inj same)
      cases label with
      | Label l => exact ⟨l, rfl, found⟩
      | _ => simp [Frontend.Context.jumpTarget] at found
    · cases single
  all_goals
    refine .inl ⟨by decide, ?_⟩
    simp only [lowerSingle] at single
    split at single
    · exact (FullBeam.Instr.jump.inj (Option.some.inj single)).symm
    · cases single

/-- A lowering that starts with a `jump` is that `jump` alone. -/
theorem jump_lowered {ctx : Frontend.Context} {pc target : Nat} {ins : beam.BeamInstr}
    {rest : List LiftGuard.SourceInstruction}
    (lowered : LiftGuard.lowerSource ctx pc ins = some (.reference (.jump target) :: rest)) :
    rest = [] ∧ ins.opcode.val ∈ jumpOpcodes ∧ ((ins.opcode.val ≠ 61 ∧ target = pc + 1) ∨
      (ins.opcode.val = 61 ∧ ∃ l, ins.args.val = [.Label l] ∧ ctx.jumpTarget (.Label l) = some target)) := by
  obtain ⟨l, low, rfl⟩ := float_lowered lowered
  have listed : ins.opcode.val ∈ jumpOpcodes := lowered_origin low (first := .jump target) rfl
  have other : ins.opcode.val ≠ 24 ∧ ins.opcode.val ≠ 182 := by
    constructor <;> intro same <;> rw [same] at listed <;> revert listed <;> decide
  unfold Frontend.lowerInstruction at low
  split at low
  · rename_i same _
    exact absurd same other.1
  · rename_i same _
    exact absurd same other.2
  · obtain ⟨i, single, same⟩ := Option.map_eq_some_iff.mp low
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    exact ⟨rfl, listed, single_jump listed single⟩

/-- Only a `jump` has a `jump` as its source image. -/
theorem image_jump {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {point : Point} {target : Nat}
    {first : LiftGuard.SourceInstruction} (image : SourceImage real point first (.reference (.jump target))) :
    first = .reference (.jump target) := by
  unfold SourceImage at image
  cases first with
  | reference i =>
    cases i with
    | exec op a w fl =>
      exfalso
      cases op
      case makeFun f =>
        simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
        cases h : LiftSourceNames.canonicalPrimitive real.names (.makeFun f) <;> rw [h] at image <;> cases image
      all_goals cases image
    | callFun fn args mode =>
      exfalso
      simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction, LiftIndirect.foldInstruction]
        at image
      repeat' split at image
      all_goals cases image
    | _ => first | exact image.symm | (exfalso; cases image)
  | _ => exfalso; cases image

/-! ## The sites -/

/-- **A placed `jump` is a continuing site**, whatever bytecode it lowers. -/
theorem placed_jump_site {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t : State World}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame) {target : Nat}
    (fetched : folded.fetch s.frame.point = some (.reference (.jump target))) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  obtain ⟨ins, first, rest, found, lowered, image⟩ :=
    placementDecodes_of_pieces placementPieces runtime core real lifted folded s t _ setting site fetched
  obtain rfl := image_jump image
  obtain ⟨rfl, listed, ⟨other, rfl⟩ | ⟨isJump, l, operand, resolved⟩⟩ := jump_lowered lowered
  swap
  · exact LiftLabelJump.jump_label_site setting codeFits site found (UScalar.eq_of_val_eq (by rw [isJump]; rfl)) operand
      resolved fetched
  have offset := inBlock runtime core real lifted folded s t ins _ setting site found lowered
  obtain ⟨stop, stopAt⟩ := site.stop_exists
  by_cases isLabel : ins.opcode = 1#u16
  · by_cases within : site.bytecode < stop
    · exact ⟨none, .placed site (.label found isLabel fetched stopAt within offset)⟩
    · have le := site.le_stop stopAt
      have atEnd : site.bytecode.val = stop.val := by
        have : ¬ site.bytecode.val < stop.val := within
        omega
      exact fallthrough_site edgeArgsRead placementEntered setting codeFits site found (by rw [isLabel]; rfl) stopAt
        atEnd fetched offset
  have within := site.before_stop_of_not_label stopAt found
    (fun same => isLabel (same.trans (by with_unfolding_all rfl)))
  have opcodeOf {n : U16} (same : ins.opcode.val = n.val) : ins.opcode = n := UScalar.eq_of_val_eq same
  have line (isLine : LiftLineSite.LineOpcode ins.opcode) :
      ∃ width, ContinuingSite runtime folded lifted core s t width :=
    have ⟨width, step⟩ := LiftLineSite.line_local_step site setting.links (uniqueIds core real) site.lifted.rows found
      isLine stopAt within fetched offset
    ⟨width, .placed site step⟩
  simp only [jumpOpcodes, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with op | op | op | op | op | op | op | op | op
  · exact absurd (opcodeOf (n := 1#u16) op) isLabel
  · obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
    exact (LiftF0Rows.int_code_end_fails found (opcodeOf (n := 3#u16) op) dispatch).elim
  · exact LiftB0Frame.frame_reset_site site found (.inl op) fetched stopAt within offset
  · exact LiftB0Frame.frame_reset_site site found (.inr op) fetched stopAt within offset
  · exact absurd op other
  · exact line (.inl (opcodeOf (n := 149#u16) op))
  · exact line (.inr (.inl (opcodeOf (n := 153#u16) op)))
  · exact line (.inr (.inr (.inl (opcodeOf (n := 183#u16) op))))
  · exact line (.inr (.inr (.inr (opcodeOf (n := 184#u16) op))))

/-! ## The family -/

/-- **G4 for the `jump` family.** -/
theorem jump_family : FamilySites .jump := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t s'
    events instruction reached _ fetched family agree _
  obtain ⟨target, rfl⟩ : ∃ target, instruction = .reference (.jump target) := by
    cases instruction with
    | reference f =>
      cases f with
      | jump target => exact ⟨target, rfl⟩
      | exec op a w fl => cases op <;> cases family
      | _ => cases family
    | _ => cases family
  have inv := caughtInv_reachable setting clean reached
  rcases agree.active with placed | landing | label | pieces
  · obtain ⟨site⟩ := placed
    exact placed_jump_site setting shape.codeFits site fetched
  · obtain ⟨handler, _, exc, caught, _⟩ := landing.1
    obtain ⟨place, head, slot, after⟩ := inv.caught handler exc caught
    have point (pc : Nat) (same : s.frame.point.pc = pc) : s.frame.point = ⟨s.frame.point.modAtom, pc⟩ := by rw [← same]
    rcases place with here | next
    · rw [← point _ here, ← here] at head
      exact ⟨some 0, .landingLabel landing.1 caught here head⟩
    · exfalso
      rw [← point _ next] at after
      rcases after with after | after <;> rw [fetched] at after <;> cases after
  · exact ⟨some 0, .blockLabel label (pendingDecodes runtime core real lifted folded s t setting label)⟩
  · rcases pieces with @⟨sourceStart, targetStart, bytecode, label, jumpTo, site, found, opcode, args,
      resolved, sourceEq, targetEq⟩ | piece
    · obtain ⟨ins, lowered, insAt, lowerRun, _, each⟩ :=
        placementPieces runtime core real lifted folded ⟨sourceStart, s.stack, s.process⟩
          ⟨targetStart, t.stack, t.process⟩ setting site
      rw [found] at insAt
      obtain rfl := Option.some.inj insAt
      have lowering : LiftGuard.lowerSource site.context sourceStart.point.pc bytecode =
          some [.reference (.exec .recvNext [] []), .reference (.jump jumpTo)] := by
        unfold LiftGuard.lowerSource
        rw [Frontend.lower_loop_rec_end _ _ _ label (by rw [opcode]; rfl) args, resolved]
        rfl
      obtain rfl := Option.some.inj (lowerRun.symm.trans lowering)
      obtain ⟨other, fetchedNext, image⟩ := each 1 (.reference (.jump jumpTo)) rfl
      obtain rfl : other = .reference (.jump jumpTo) := image
      exact LiftLabelJump.recv_end_site setting shape.codeFits agree site found opcode args resolved sourceEq targetEq
        (by rw [sourceEq]; exact fetchedNext)
    · exfalso
      obtain ⟨fail, c, _, lowered, other, _, _, lowerRun, fetchedPiece, image⟩ :=
        piece.source_command placementPieces setting
      obtain rfl := Option.some.inj (fetched.symm.trans fetchedPiece)
      obtain ⟨op, _, _, _, rfl, -⟩ := LiftCleanEntry.bsMatchPiece_binary lowerRun
      cases image_jump image

/-- **G5 for the `jump` family**: a jump always continues. -/
theorem jump_stops : FamilyStops .jump := by
  intro World runtime core _ real lifted folded entry linkedEntry _ _ _ _ _ _ _ s t instruction _ _ fetched family _
    noNext
  exfalso
  cases instruction with
  | reference f =>
    cases f with
    | jump target =>
      obtain ⟨events, s', next⟩ := jump_next runtime s target
      exact noNext events s' ((LiftGuard.source_fetch_reference runtime folded s fetched).trans next)
    | exec op a w fl => cases op <;> cases family
    | _ => cases family
  | _ => cases family

/-- **G4 for the `jump` family**, generalized to `ReachableDrain` + `notStuck`. -/
theorem jump_family_drain : FamilySitesDrain .jump := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape _ clean _ _ _ s t s'
    events instruction reached _ _ fetched family agree _
  obtain ⟨target, rfl⟩ : ∃ target, instruction = .reference (.jump target) := by
    cases instruction with
    | reference f =>
      cases f with
      | jump target => exact ⟨target, rfl⟩
      | exec op a w fl => cases op <;> cases family
      | _ => cases family
    | _ => cases family
  have inv := LiftCleanEntry.caughtInv_reachableDrain setting clean reached
  rcases agree.active with placed | landing | label | pieces
  · obtain ⟨site⟩ := placed
    exact placed_jump_site setting shape.codeFits site fetched
  · obtain ⟨handler, _, exc, caught, _⟩ := landing.1
    obtain ⟨place, head, slot, after⟩ := inv.caught handler exc caught
    have point (pc : Nat) (same : s.frame.point.pc = pc) : s.frame.point = ⟨s.frame.point.modAtom, pc⟩ := by rw [← same]
    rcases place with here | next
    · rw [← point _ here, ← here] at head
      exact ⟨some 0, .landingLabel landing.1 caught here head⟩
    · exfalso
      rw [← point _ next] at after
      rcases after with after | after <;> rw [fetched] at after <;> cases after
  · exact ⟨some 0, .blockLabel label (pendingDecodes runtime core real lifted folded s t setting label)⟩
  · rcases pieces with @⟨sourceStart, targetStart, bytecode, label, jumpTo, site, found, opcode, args,
      resolved, sourceEq, targetEq⟩ | piece
    · obtain ⟨ins, lowered, insAt, lowerRun, _, each⟩ :=
        placementPieces runtime core real lifted folded ⟨sourceStart, s.stack, s.process⟩
          ⟨targetStart, t.stack, t.process⟩ setting site
      rw [found] at insAt
      obtain rfl := Option.some.inj insAt
      have lowering : LiftGuard.lowerSource site.context sourceStart.point.pc bytecode =
          some [.reference (.exec .recvNext [] []), .reference (.jump jumpTo)] := by
        unfold LiftGuard.lowerSource
        rw [Frontend.lower_loop_rec_end _ _ _ label (by rw [opcode]; rfl) args, resolved]
        rfl
      obtain rfl := Option.some.inj (lowerRun.symm.trans lowering)
      obtain ⟨other, fetchedNext, image⟩ := each 1 (.reference (.jump jumpTo)) rfl
      obtain rfl : other = .reference (.jump jumpTo) := image
      exact LiftLabelJump.recv_end_site setting shape.codeFits agree site found opcode args resolved sourceEq targetEq
        (by rw [sourceEq]; exact fetchedNext)
    · exfalso
      obtain ⟨fail, c, _, lowered, other, _, _, lowerRun, fetchedPiece, image⟩ :=
        piece.source_command placementPieces setting
      obtain rfl := Option.some.inj (fetched.symm.trans fetchedPiece)
      obtain ⟨op, _, _, _, rfl, -⟩ := LiftCleanEntry.bsMatchPiece_binary lowerRun
      cases image_jump image

/-- **G5 for the `jump` family**, generalized to `ReachableDrain` + `notStuck`. -/
theorem jump_stops_drain : FamilyStopsDrain .jump := by
  intro World runtime core _ real lifted folded entry linkedEntry _ _ _ _ _ _ _ s t instruction _ _ _ fetched family _
    noNext
  exfalso
  cases instruction with
  | reference f =>
    cases f with
    | jump target =>
      obtain ⟨events, s', next⟩ := jump_next runtime s target
      exact noNext events s' ((LiftGuard.source_fetch_reference runtime folded s fetched).trans next)
    | exec op a w fl => cases op <;> cases family
    | _ => cases family
  | _ => cases family

end BeamcProofs.Top.LiftJumpFamily
