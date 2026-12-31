import BeamcProofs.Sim.BeamToSsa.LiftBinaryMatchRows

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

open Aeneas Aeneas.Std BeamcCore.Opt Lean
open Spec FullMachine
open BeamcProofs.Opt.Extracted

local macro "liftLowering " field:ident : term =>
  pure (mkIdent (mkPrivateNameCore `BeamcProofs.Sim.BeamToSsa.LiftSsaExt
    (`BeamcProofs.Sim.BeamToSsa.LiftSsaExt ++ field.getId)))

local macro "unfold_lift " field:ident : tactic =>
  let actual := mkIdent (mkPrivateNameCore `BeamcProofs.Sim.BeamToSsa.LiftSsaExt
    (`BeamcProofs.Sim.BeamToSsa.LiftSsaExt ++ field.getId))
  `(tactic| unfold $actual:ident)

local macro "unfold_prim " field:ident : tactic =>
  let actual := mkIdent (mkPrivateNameCore `BeamcProofs.Spec.FullPrim
    (`BeamcProofs.Spec ++ field.getId))
  `(tactic| unfold $actual:ident)

theorem get_position_live {World : Type} (runtime : Runtime World) (caller : Nat)
    {proc : Process World} {address : Nat} {ctx : MatchCtx}
    (live : proc.heap[address]? = some ctx) :
    Prim.eval runtime caller proc .bsGetPosition [.matchCtx address] =
      .values [.int ctx.position] proc := by
  unfold Prim.eval
  dsimp only
  unfold_prim evalIndependent
  dsimp only
  unfold_prim getCtx
  dsimp only
  rw [live]
  rfl

theorem set_position_live {World : Type} (runtime : Runtime World) (caller : Nat)
    {proc : Process World} {address position : Nat} {ctx : MatchCtx}
    (live : proc.heap[address]? = some ctx) (valid : position ≤ ctx.slice.bits.length) :
    Prim.eval runtime caller proc .bsSetPosition [.matchCtx address, .int position] =
      .values [] { proc with heap := proc.heap.set! address { ctx with position } } := by
  unfold Prim.eval
  dsimp only
  unfold_prim evalIndependent
  dsimp only
  unfold_prim getCtx
  dsimp only
  rw [live]
  simp [MatchCtx.seek, valid]

/-- A sized read and a restore to the position obtained from the live match
context leave the whole original process available for a second read. -/
theorem restore_after_binary_read {World : Type} (runtime : Runtime World) (caller : Nat)
    {proc : Process World} {address : Nat} {original : MatchCtx}
    {unit width : Nat} (size : Int)
    (live : proc.heap[address]? = some original)
    (sized : segmentWidth (.int size) unit = some width)
    (fits : original.position + width ≤ original.slice.bits.length) :
    let advanced := { original with position := original.position + width }
    let next := { proc with heap := proc.heap.set! address advanced }
    let bits := BitSlice.mk ((original.slice.bits.drop original.position).take width)
    Prim.eval runtime caller proc .bsGetPosition [.matchCtx address] =
      .values [.int original.position] proc ∧
    Prim.eval runtime caller proc (.bsGetBinary unit) [.matchCtx address, .int size] =
      .values [.bitstring bits] next ∧
    Prim.eval runtime caller next .bsSetPosition [.matchCtx address, .int original.position] =
      .values [] proc := by
  intro advanced next bits
  have inside := (Array.getElem?_eq_some_iff.mp live).1
  have old := (Array.getElem?_eq_some_iff.mp live).2
  have newLive : next.heap[address]? = some advanced :=
    Array.getElem?_setIfInBounds_self_of_lt inside
  have restored : next.heap.set! address original = proc.heap := by
    change (proc.heap.setIfInBounds address advanced).setIfInBounds address original = proc.heap
    rw [Array.setIfInBounds_setIfInBounds, Array.setIfInBounds_def, dite_eq_left inside]
    rw [← old, Array.set_getElem_self]
  refine ⟨get_position_live runtime caller live, ?_, ?_⟩
  · simpa only [fits, ite_true] using get_binary_numeric runtime caller size live sized
  · have legal : original.position ≤ advanced.slice.bits.length := by
      change original.position ≤ original.slice.bits.length
      omega
    have seek := set_position_live runtime caller newLive legal
    change _ = PrimOutcome.values [] { proc with heap := next.heap.set! address original } at seek
    simpa only [restored] using seek

private def capturePosition (context saved : ssa.ValId) : ssa.SsaInstr :=
  .Prim (alloc.vec.Vec.from [saved] (by scalar_tac)) .BsGetPosition
    (alloc.vec.Vec.from [context] (by scalar_tac)) none

private def restorePosition (context saved : ssa.ValId) : ssa.SsaInstr :=
  .Prim (alloc.vec.Vec.new _) .BsSetPosition
    (alloc.vec.Vec.from [context, saved] (by scalar_tac)) none

private def startMatch (input context : ssa.ValId) : ssa.SsaInstr :=
  .Prim (alloc.vec.Vec.from [context] (by scalar_tac)) .BsStartMatch
    (alloc.vec.Vec.from [input] (by scalar_tac)) (some 1#u32)

private def readBinary (unit : U32) (context size result : ssa.ValId) : ssa.SsaInstr :=
  .Prim (alloc.vec.Vec.from [result] (by scalar_tac)) (.BsGet .Binary unit 0#u32)
    (alloc.vec.Vec.from [context, size] (by scalar_tac)) (some 1#u32)

private def replayEntry (b : ssa.SsaBlock) (unit : U32)
    (input context size saved first replayed : ssa.ValId) : ssa.SsaBlock :=
  { b with
    instrs := alloc.vec.Vec.from [startMatch input context, capturePosition context saved,
      readBinary unit context size first, restorePosition context saved, readBinary unit context size replayed]
      (by scalar_tac)
    term := .Return (alloc.vec.Vec.from [replayed] (by scalar_tac)) }

private def replayMiss (onMiss : ssa.ValId) : ssa.SsaBlock :=
  ⟨1#u32, alloc.vec.Vec.new _, alloc.vec.Vec.new _, .Return (alloc.vec.Vec.from [onMiss] (by scalar_tac))⟩

private def replayFunction (f : ssa.SsaFunction) (b : ssa.SsaBlock) (unit : U32)
    (input context size saved first replayed onMiss : ssa.ValId) : ssa.SsaFunction :=
  { f with
    blocks := alloc.vec.Vec.from
      [replayEntry b unit input context size saved first replayed, replayMiss onMiss] (by scalar_tac) }

/-- Link a match start, position save, binary read, restore and second read. -/
def binaryReplayProgram (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (unit : U32) (input context size saved first replayed onMiss : ssa.ValId) : ssa.SsaProgram :=
  { p with
    functions := alloc.vec.Vec.from
      [replayFunction f b unit input context size saved first replayed onMiss] (by scalar_tac) }

/-- The actual linked function contains the position save and restore between
ordinary reference rows. Both binary reads use the same context and size,
and all three ordinary failure edges point to the failure return. -/
theorem binary_replay_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (unit : U32) (input context size saved first replayed onMiss : ssa.ValId) :
    let core := binaryReplayProgram p f b unit input context size saved first replayed onMiss
    let operand := CoreToFullSsa.operand b.params.val
    let slot := CoreToFullSsa.slot b.params.val
    let readRow := fun dst => FullSsa.Block.prim
      ⟨.bsGetBinary unit.val, [operand context, operand size], [slot dst], some 6⟩
    let code := ([FullSsa.Block.prim ⟨.bsStartMatch, [operand input], [slot context], some 6⟩,
      .prim ⟨.bsGetPosition, [operand context], [slot saved], none⟩,
      readRow first, .prim ⟨.bsSetPosition, [operand context, operand saved], [], none⟩, readRow replayed,
      .control (.retMany [operand replayed]), .control (.retMany [operand onMiss])].map
        LiftSsaExt.Block.reference).toArray
    ∃ tables rows,
      LiftSsaExt.program (funIndex := none) core external = some (.extended tables rows) ∧
      LinkedFunctionRows core ∧ rows f.mod_atom.val = code := by
  intro core operand slot readRow code
  let entry := replayEntry b unit input context size saved first replayed
  let miss := replayMiss onMiss
  let fn := replayFunction f b unit input context size saved first replayed onMiss
  let link := CoreToFullSsa.programLink (funIndex := none) core
  let initRow : FullSsa.Block := .prim ⟨.bsStartMatch, [operand input], [slot context], some 6⟩
  let savedRow : FullSsa.Block := .prim ⟨.bsGetPosition, [operand context], [slot saved], none⟩
  let seekRow : FullSsa.Block := .prim ⟨.bsSetPosition, [operand context, operand saved], [], none⟩
  let returned : FullSsa.Block := .control (.retMany [operand replayed])
  let missed : FullSsa.Block := .control (.retMany [operand onMiss])
  have instructions : entry.instrs.val = [startMatch input context, capturePosition context saved,
      readBinary unit context size first, restorePosition context saved, readBinary unit context size replayed] := rfl
  have blocks : fn.blocks.val = [entry, miss] := rfl
  have rejectedRead : CoreToFullSsa.instr fn 0 entry.params.val (readBinary unit context size first) link =
      none := rfl
  have rejected : CoreToFullSsa.function fn 0 (fun _ => none) link = none := by
    simp [CoreToFullSsa.function, blocks, CoreToFullSsa.block, instructions, rejectedRead]
  have entryCode : (liftLowering block) (.ofProgram core) fn 0 entry.params.val link entry =
      some ([initRow, savedRow, readRow first, seekRow, readRow replayed, returned].map
        LiftSsaExt.Block.reference) := rfl
  have missCode : (liftLowering block) (.ofProgram core) fn 0 entry.params.val link miss =
      some [.reference missed] := rfl
  have lowered : LiftSsaExt.function (.ofProgram core) fn 0 link = some code := by
    simp [LiftSsaExt.function, blocks, entryCode, missCode, code, initRow, savedRow, seekRow, returned, missed]
  have coverage (offset : Nat) (row : LiftSsaExt.Block) (fetched : code[offset]? = some row) :
      (lowerBlock row offset).isSome := by
    dsimp only [code] at fetched
    rw [List.getElem?_toArray, List.getElem?_map] at fetched
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp fetched
    rfl
  obtain ⟨tables, rows, linked, covered, installed⟩ :=
    singleton_extended_link (p := core) (f := fn) (external := external) rfl rejected lowered coverage
  exact ⟨tables, rows, linked, (extended_representable_iff linked).mp covered, installed⟩

end BeamcProofs.Sim.BeamToSsa.LiftVertical
