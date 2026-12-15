/-
**The `jump` family on F0 programs (Front C).** Under the allowlist the only source jumps are the
lowerings of `label` (1), `int_code_end` (3) and `line` (153), each `jump (pc + 1)` (`f0_lowered`).
A reachable agreeing pair is a placement or a pending block label (`F0PlacedOrLabel`); the pending
label is `ContinuingSite.blockLabel`, and a placement decodes (`PlacementDecodes`) to one of the
three inert opcodes, whose sites are `JumpPlacedF0`.
-/
import BeamcProofs.Top.LiftHopF0Lowered

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

/-- The image of a reference jump is the jump itself (no record, name or closure-tail rewrite
touches it). -/
theorem sourceImage_jump {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core} {point : Point}
    {pc : Nat} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference (.jump pc)) instruction) :
    instruction = .reference (.jump pc) := by
  simpa [SourceImage, LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
    LiftSourceNames.resolveRecords] using image

theorem primFamily_ne_jump (p : Prim) : primFamily p ≠ .jump := by
  cases p <;> simp [primFamily]

/-- **The placed sites of the three inert F0 opcodes (Front C).** At a placement whose bytecode
is `label`, `int_code_end` or `line`, fetching `jump (pc + 1)`, the pair is a continuing site. -/
def JumpPlacedF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World)
    (ins : beamc_core.beam.BeamInstr),
    Setting runtime core real lifted folded → F0Only real → F0CodeFits real →
    (site : LiftMixed.FramePlacement core s.frame t.frame) →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins →
    ins.opcode.val ∈ [1, 3, 153] →
    folded.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))) →
    LiftMixed.StatesAgree core lifted s t →
    ∃ width, LiftMixed.ContinuingSite runtime folded lifted core s t width

/-- **`FamilySitesF0 .jump`.** -/
theorem jump_f0 (placedOrLabel : F0PlacedOrLabel) (placed : F0Placed) (sites : JumpPlacedF0) :
    FamilySitesF0 .jump := by
  intro bridge pending World runtime core _ real lifted folded entry linkedEntry setting allowed _ _tailBif codeFits
    noHandlers uncaught empty _ entryAgree s t s' events instruction reached _ fetched family agree _
  rcases placedOrLabel runtime core real lifted folded entry linkedEntry setting allowed noHandlers uncaught
      empty entryAgree s t reached agree with placedSite | label
  · obtain ⟨site⟩ : Nonempty (LiftMixed.FramePlacement core s.frame t.frame) := placedSite
    obtain ⟨ins, first, rest, code, lowered, image⟩ :=
      bridge runtime core real lifted folded s t instruction setting allowed site fetched
    have f0 := placed runtime core real lifted folded s.frame t.frame ins setting allowed site code
    rcases f0_lowered f0 lowered with ⟨op, hl⟩ | ⟨_, hl⟩ | ⟨_, _, hl⟩ | ⟨_, _, _, _, _, _, _, _, hl⟩ |
        ⟨_, _, _, _, _, _, _, _, hl⟩ | ⟨_, _, _, _, _, _, _, hl⟩ | ⟨_, _, _, _, _, _, _, hl⟩ | ⟨_, _, _, _, _, _, hl⟩
    rotate_right
    · obtain ⟨rfl, -⟩ := List.cons.inj hl
      rw [image_gcSafepoint image] at family
      simp [instrFamily, primFamily] at family
    · obtain ⟨rfl, -⟩ := List.cons.inj hl
      obtain rfl := sourceImage_jump image
      exact sites runtime core real lifted folded s t ins setting allowed codeFits site code op fetched agree
    all_goals
      obtain ⟨rfl, -⟩ := List.cons.inj hl
      simp only [SourceImage, LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
    · subst image; simp [LiftIndirect.foldInstruction, instrFamily] at family
    · subst image; simp [LiftIndirect.foldInstruction, instrFamily] at family
    · cases h : LiftSourceNames.canonicalPrimitive real.names .move <;>
        simp [h, LiftIndirect.foldInstruction] at image <;> subst image <;>
        simp [instrFamily, primFamily_ne_jump] at family
    · subst image; simp [LiftIndirect.foldInstruction, instrFamily] at family
    · subst image; simp [LiftIndirect.foldInstruction, instrFamily] at family
    · subst image; simp [LiftIndirect.foldInstruction, instrFamily] at family
  · exact ⟨some 0, .blockLabel label (pending runtime core real lifted folded s t setting allowed label)⟩

/-- **The families an F0 program reaches.** Every instruction fetched at a reachable agreeing
pair of an F0 program is a `jump` (label / line / int_code_end), a `try` (`func_info`'s raise),
a `call` (`return`, `call_ext_only`) or an `arith` (`move`). -/
theorem f0_instruction_family (placedOrLabel : F0PlacedOrLabel) (placed : F0Placed)
    (bridge : PlacementDecodesF0) (pending : PendingDecodesF0)
    {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry linkedEntry s t : State World}
    {instruction : LiftGuard.SourceInstruction}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real)
    (noHandlers : entry.frame.handlers = []) (uncaught : entry.frame.caught = none)
    (empty : entry.stack = [])
    (entryAgree : LiftMixed.StatesAgree core lifted entry linkedEntry)
    (reached : Reachable (LiftGuard.sourceStep runtime folded) entry s)
    (agree : LiftMixed.StatesAgree core lifted s t)
    (fetched : folded.fetch s.frame.point = some instruction) :
    instrFamily instruction = .jump ∨ instrFamily instruction = .try ∨
      instrFamily instruction = .call ∨ instrFamily instruction = .arith ∨
      instrFamily instruction = .frame := by
  rcases placedOrLabel runtime core real lifted folded entry linkedEntry setting allowed noHandlers uncaught
      empty entryAgree s t reached agree with placedSite | label
  · obtain ⟨site⟩ : Nonempty (LiftMixed.FramePlacement core s.frame t.frame) := placedSite
    obtain ⟨ins, first, rest, code, lowered, image⟩ :=
      bridge runtime core real lifted folded s t instruction setting allowed site fetched
    have f0 := placed runtime core real lifted folded s.frame t.frame ins setting allowed site code
    rcases f0_lowered f0 lowered with ⟨_, hl⟩ | ⟨_, hl⟩ | ⟨_, _, hl⟩ | ⟨_, _, _, _, _, _, _, _, hl⟩ |
        ⟨_, _, _, _, _, _, _, _, hl⟩ | ⟨_, _, _, _, _, _, _, hl⟩ | ⟨_, _, _, _, _, _, _, hl⟩ | ⟨_, _, _, _, _, _, hl⟩
    all_goals
      obtain ⟨rfl, -⟩ := List.cons.inj hl
      simp only [SourceImage, LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction,
        LiftSourceNames.canonicalPrimitive, Option.map_some, Option.getD_some] at image
      subst image
      simp [LiftIndirect.foldInstruction, instrFamily, primFamily]
  · rw [pending runtime core real lifted folded s t setting allowed label] at fetched
    cases fetched
    simp [instrFamily]

/-- **The families no F0 instruction reaches close vacuously.** -/
theorem vacuous_f0 (placedOrLabel : F0PlacedOrLabel) (placed : F0Placed) {fam : Family}
    (notJump : fam ≠ .jump) (notTry : fam ≠ .try) (notCall : fam ≠ .call) (notArith : fam ≠ .arith)
    (notFrame : fam ≠ .frame) :
    FamilySitesF0 fam := by
  intro bridge pending World runtime core _ real lifted folded entry linkedEntry setting allowed _ _ _
    noHandlers uncaught empty _ entryAgree s t s' events instruction reached _ fetched family agree _
  rcases f0_instruction_family placedOrLabel placed bridge pending setting allowed noHandlers uncaught
      empty entryAgree reached agree fetched with h | h | h | h | h <;> rw [family] at h <;> contradiction

end BeamcProofs.Top.LiftHopGeneric
