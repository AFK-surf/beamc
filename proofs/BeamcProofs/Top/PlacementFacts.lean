import BeamcProofs.Top.CaughtAtHeadReal
import BeamcProofs.Top.LiftHopF0AtStop
import BeamcProofs.Top.LiftHopShared

/-! # The shared placement facts, for every program (G3b)

`LiftHopShared` states what every G4 family needs of a frame placement; the F0 versions
(`placementDecodesF0`, `pendingDecodesF0`, `placementInsideF0`, `inBlockF0`) use that an F0 instruction
is one source piece wide. Here they are theorems for every real lifter output:

* `placementPieces`: the placed bytecode instruction lowers to a nonempty row, and the folded source
  fetches the image of each piece;
* `inBlockWidth` / `inBlock`: the next bytecode index stands that many source PCs on;
* `placementInsideAll`: a placement whose source instruction is no `jump` is strictly inside its block;
* `pendingDecodes`: a pending block label fetches the label's jump.

The source lays its rows end to end at `instructionOffsets` (`flatten_scanl`), each as wide as
`instructionWidth` reserves (`lowerSource_width`). A placement at its block's end stands on the next
block's label (`FramePlacement.at_stop_label`), so there is an instruction at every placement.
-/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcCore.Lift.ssa.lift (FnLift)

/-- A row the source lowers is not empty. -/
theorem instructionWidth_pos (m : beamc_core.beam.BeamModule) (ins : beamc_core.beam.BeamInstr) :
    1 ≤ Frontend.instructionWidth m ins := by
  unfold Frontend.instructionWidth
  split <;> omega

/-- **One row of the placed module's source.** The instruction at bytecode index `k`, whose row starts at
source PC `pcK`, lowers there; the next index starts after the row; and the folded source fetches the
image of each piece. -/
theorem placed_row {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} (setting : Setting runtime core real lifted folded) {s t : Frame}
    (site : LiftMixed.FramePlacement core s t) {k pcK : Nat} {ins : beamc_core.beam.BeamInstr}
    (found : site.lifted.input.m.code.val[k]? = some ins) (offset : site.context.offsets[k]? = some pcK) :
    ∃ row, LiftGuard.lowerSource site.context pcK ins = some row ∧ row ≠ [] ∧
      site.context.offsets[k + 1]? = some (pcK + row.length) ∧
      ∀ (q : Nat) (piece : LiftGuard.SourceInstruction), row[q]? = some piece →
        ∃ instruction, folded.fetch ⟨site.context.modAtom, pcK + q⟩ = some instruction ∧
          SourceImage real ⟨site.context.modAtom, pcK + q⟩ piece instruction := by
  obtain ⟨ctxModule, offsets, -, pieces, piecesRun, fetchEq⟩ := placement_module_pieces setting site
  unfold LiftGuard.sourcePieces at piecesRun
  have rel := List.mapM_eq_some_iff_forall₂.mp piecesRun
  have widths : List.Forall₂ (fun ins r => r.length = Frontend.instructionWidth site.context.module ins)
      site.context.module.code.val pieces := by
    rw [← List.zipIdx_map_fst 0 site.context.module.code.val, List.forall₂_map_left_iff]
    refine forall₂_imp_mem rel fun ⟨ins, i⟩ _ r h => ?_
    obtain ⟨_, -, low⟩ := Option.bind_eq_some_iff.mp h
    exact lowerSource_width low
  have atZip : site.context.module.code.val.zipIdx[k]? = some (ins, k) := by
    rw [List.getElem?_zipIdx, ctxModule, found]
    simp
  obtain ⟨row, atRow, produced⟩ := forall₂_getElem? rel atZip
  obtain ⟨pc', off', low⟩ := Option.bind_eq_some_iff.mp produced
  obtain rfl := Option.some.inj (offset.symm.trans off')
  have wide := lowerSource_width low
  have atScan : (site.lifted.input.m.code.val.scanl
      (fun pc ins => pc + Frontend.instructionWidth site.lifted.input.m ins) 0)[k]? = some pcK := by
    rw [offsets] at offset
    simpa only [Frontend.instructionOffsets, List.getElem?_toArray] using offset
  refine ⟨row, low, ?_, ?_, fun q piece atPiece => ?_⟩
  · intro empty
    have := instructionWidth_pos site.context.module ins
    rw [empty] at wide
    simp only [List.length_nil] at wide
    omega
  · have next := scanl_succ (fun pc ins => pc + Frontend.instructionWidth site.lifted.input.m ins) atScan found
    rw [offsets, wide, ctxModule]
    simpa only [Frontend.instructionOffsets, List.getElem?_toArray] using next
  · obtain ⟨off, start, inside⟩ := flatten_scanl _ widths (start := 0) atRow
    rw [ctxModule, atScan, Nat.zero_add] at start
    obtain rfl := Option.some.inj start
    have flat := inside q (List.getElem?_eq_some_iff.mp atPiece).1
    refine ⟨_, ?_, rfl⟩
    rw [fetchEq, flat, atPiece]
    rfl

/-- **There is an instruction at every placement**: the lifter dispatches it when the placement is
inside its block, and at the block's end it is the next block's label. -/
theorem placed_instruction {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame}
    (site : LiftMixed.FramePlacement core s t) :
    ∃ ins, site.lifted.input.m.code.val[site.bytecode.val]? = some ins := by
  obtain ⟨stop, stopAt⟩ := site.stop_exists
  have le := site.le_stop stopAt
  by_cases within : site.bytecode.val < stop.val
  · obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
    unfold FnLift.lift_instr at dispatch
    obtain ⟨ins, at_, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp dispatch
    obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ at_
    exact ⟨_, List.getElem?_eq_getElem inside⟩
  · have label := site.at_stop_label stopAt (by omega)
    unfold LiftF0Split.opAt at label
    obtain ⟨ins, at_, -⟩ := Option.map_eq_some_iff.mp label
    exact ⟨ins, by rw [show site.bytecode.val = stop.val by omega]; exact at_⟩

/-- A frame's point, in terms of the placed module. -/
private theorem point_eq {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame}
    (site : LiftMixed.FramePlacement core s t) (pc : Nat) :
    ({ s.point with pc := pc } : Point) = ⟨site.context.modAtom, pc⟩ := by
  rw [← site.sourceMod]

/-- **`PLACEMENT-PIECES`.** -/
theorem placementPieces : PlacementPieces := by
  intro World runtime core _ real lifted folded s t setting site
  obtain ⟨ins, found⟩ := placed_instruction site
  obtain ⟨row, low, nonempty, -, each⟩ := placed_row setting site found site.sourcePc
  refine ⟨ins, row, found, low, nonempty, fun k piece at_ => ?_⟩
  rw [point_eq site]
  exact each k piece at_

/-- **`IN-BLOCK`, general form.** -/
theorem inBlockWidth : InBlockWidth := by
  intro World runtime core _ real lifted folded s t setting site
  obtain ⟨ins, found⟩ := placed_instruction site
  obtain ⟨row, low, -, next, -⟩ := placed_row setting site found site.sourcePc
  exact ⟨ins, row, found, low, next⟩

/-- **`IN-BLOCK`.** -/
theorem inBlock : InBlock := inBlock_of_width inBlockWidth

/-- A `label` lowers to the jump to the next row. -/
private theorem label_row {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {row : List LiftGuard.SourceInstruction} (op : ins.opcode.val = 1)
    (low : LiftGuard.lowerSource ctx pc ins = some row) : row = [.reference (.jump (pc + 1))] := by
  obtain ⟨is, ref, rfl⟩ := lowerSource_reference_of (.inl op) low
  obtain rfl := Frontend.lowerInstruction_label op ref
  rfl

/-- The source image of a jump is the jump. -/
private theorem image_jump {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {point : Point} {target : Nat} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference (.jump target)) instruction) :
    instruction = .reference (.jump target) := image

/-- **`PLACEMENT-INSIDE`.** Only a `label` stands at its block's end, and it lowers to a `jump`. -/
theorem placementInsideAll : PlacementInsideAll := by
  intro World runtime core _ real lifted folded s t instruction setting site fetched notJump
  obtain ⟨ins, first, rest, found, low, image⟩ :=
    placementDecodes_of_pieces placementPieces runtime core real lifted folded s t instruction setting site fetched
  obtain ⟨stop, stopAt⟩ := site.stop_exists
  refine ⟨stop, stopAt, site.before_stop_of_not_label stopAt found fun label => notJump ?_⟩
  have op : ins.opcode.val = 1 := by rw [label]; with_unfolding_all rfl
  obtain ⟨rfl, -⟩ := List.cons.inj (label_row op low)
  rw [image_jump image]
  rfl

/-- **`PENDING-DECODES`.** -/
theorem pendingDecodes : PendingDecodes := by
  intro World runtime core _ real lifted folded s t setting label
  obtain ⟨site, index, ins, _, _, offset, found, opcode⟩ := label
  obtain ⟨row, low, -, -, each⟩ := placed_row setting site found offset
  have op : ins.opcode.val = 1 := by rw [opcode]; rfl
  obtain rfl := label_row op low
  obtain ⟨instruction, fetched, image⟩ := each 0 _ rfl
  obtain rfl := image_jump image
  have point : s.frame.point = ⟨site.context.modAtom, s.frame.point.pc + 0⟩ := by
    have same : s.frame.point.modAtom = site.context.modAtom := site.sourceMod
    rw [← same]
    rfl
  rw [point]
  exact fetched

end BeamcProofs.Top.LiftHopGeneric
