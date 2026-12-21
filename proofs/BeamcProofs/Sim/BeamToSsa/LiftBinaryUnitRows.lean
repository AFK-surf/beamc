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

/-- Unit checking on a live match context produces the branch's Boolean
without writing the bit cursor or changing the process. -/
theorem test_unit_live {World : Type} (runtime : Runtime World) (caller : Nat)
    {proc : Process World} {address : Nat} {cursor : MatchCtx} (unit : Nat)
    (live : proc.heap[address]? = some cursor) :
    Prim.eval runtime caller proc (.bsEnsureAtLeast 0 unit false) [.matchCtx address] =
      .values [.bool (cursor.remaining % max 1 unit == 0)] proc := by
  simpa using Prim.eval_bsEnsureAtLeast (runtime := runtime) (caller := caller)
    (width := 0) (unit := unit) false live

local macro "unfold_prim " field:ident : tactic =>
  let actual := mkIdent (mkPrivateNameCore `BeamcProofs.Spec.FullPrim
    (`BeamcProofs.Spec ++ field.getId))
  `(tactic| unfold $actual:ident)

/-- The source guard and the SSA Boolean test select the same edge on a
live context. Both outcomes preserve the process. -/
theorem source_unit_guard_live {World : Type} (runtime : Runtime World) (caller : Nat)
    {proc : Process World} {address : Nat} {cursor : MatchCtx} (unit : Nat)
    (live : proc.heap[address]? = some cursor) :
    Prim.eval runtime caller proc (.bsEnsure 0 (some unit)) [.matchCtx address] =
      (if cursor.remaining % max 1 unit == 0 then .values [] proc
        else .failed ⟨.error, .atom atomBadarg, .nil⟩ proc) := by
  unfold Prim.eval
  dsimp only
  unfold_prim evalIndependent
  dsimp only
  unfold_prim getCtx
  dsimp only
  rw [live]
  simp
  rfl

/-- After a bitstring start, the unit test works on the installed cursor
with position zero. It leaves the installed context available. -/
theorem test_unit_after_start {World : Type} (runtime : Runtime World) (caller : Nat)
    (proc : Process World) (slice : BitSlice) (unit : Nat) :
    let address := proc.heap.size
    let cursor : MatchCtx := ⟨slice, 0⟩
    let started := { proc with heap := proc.heap.push cursor }
    Prim.eval runtime caller proc .bsStartMatch [.bitstring slice] =
      .values [.matchCtx address] started ∧
    Prim.eval runtime caller started (.bsEnsureAtLeast 0 unit false) [.matchCtx address] =
      .values [.bool (slice.bits.length % max 1 unit == 0)] started := by
  intro address cursor started
  have live : started.heap[address]? = some cursor := by simp [started, address]
  exact ⟨rfl, test_unit_live runtime caller unit live⟩

private def start (input context : ssa.ValId) : ssa.SsaInstr :=
  .Prim (alloc.vec.Vec.from [context] (by scalar_tac)) .BsStartMatch
    (alloc.vec.Vec.from [input] (by scalar_tac)) (some 2#u32)

private inductive BitGuard where
  | unit (unit : U32)
  | exact (width : U64) (compound : Bool)

private def BitGuard.instruction (test : BitGuard) (context flag : ssa.ValId) : ssa.SsaInstr :=
  let op := match test with
    | .unit size => ssa.PrimOp.BsTestUnit size
    | .exact width compound =>
      if compound then ssa.PrimOp.BsEnsureExactly width else ssa.PrimOp.BsTestTail width
  .Prim (alloc.vec.Vec.from [flag] (by scalar_tac)) op
    (alloc.vec.Vec.from [context] (by scalar_tac)) none

private def BitGuard.row (test : BitGuard) (context : FullSsa.Operand) (flag : Nat) :
    LiftSsaExt.Block :=
  match test with
  | .unit size => .reference (.prim ⟨.bsEnsureAtLeast 0 size.val false, [context], [flag], none⟩)
  | .exact width _ => .primitive (.bsTestTail width.val) [context] [flag] none

private def testEntry (b : ssa.SsaBlock) (test : BitGuard) (input context flag : ssa.ValId) :
    ssa.SsaBlock :=
  { b with
    instrs := alloc.vec.Vec.from [start input context, test.instruction context flag] (by scalar_tac)
    term := .Branch flag 1#u32 (alloc.vec.Vec.new _) 2#u32 (alloc.vec.Vec.new _) }

private def returned (id : U32) (value : ssa.ValId) : ssa.SsaBlock :=
  ⟨id, alloc.vec.Vec.new _, alloc.vec.Vec.new _, .Return (alloc.vec.Vec.from [value] (by scalar_tac))⟩

private def testFunction (f : ssa.SsaFunction) (b : ssa.SsaBlock) (test : BitGuard)
    (input context flag yesValue noValue : ssa.ValId) : ssa.SsaFunction :=
  { f with
    blocks := alloc.vec.Vec.from
      [testEntry b test input context flag, returned 1#u32 yesValue, returned 2#u32 noValue]
      (by scalar_tac) }

private def guardedProgram (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (test : BitGuard) (input context flag yesValue noValue : ssa.ValId) : ssa.SsaProgram :=
  { p with
    functions := alloc.vec.Vec.from
      [testFunction f b test input context flag yesValue noValue] (by scalar_tac) }

/-- Start a live match context, test its remaining-bit alignment, and branch.
A failed start reaches the failure return before the unit row can run. -/
def binaryUnitProgram (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (unit : U32) (input context flag aligned unaligned : ssa.ValId) : ssa.SsaProgram :=
  guardedProgram p f b (.unit unit) input context flag aligned unaligned

/-- Start a live match context, test its exact remaining width, and branch. -/
def binaryTestTailProgram (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (width : U64) (input context flag matchesTail onMiss : ssa.ValId) : ssa.SsaProgram :=
  guardedProgram p f b (.exact width false) input context flag matchesTail onMiss

/-- The compound BS_MATCH command ensures the exact remaining width before
entering its success continuation. -/
def binaryEnsureExactlyProgram (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (width : U64) (input context flag matchesTail onMiss : ssa.ValId) : ssa.SsaProgram :=
  guardedProgram p f b (.exact width true) input context flag matchesTail onMiss

private theorem guarded_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (test : BitGuard) (input context flag yesValue noValue : ssa.ValId)
    (flagBool : f.val_types.val[flag.val]? = some .Bool) :
    let core := guardedProgram p f b test input context flag yesValue noValue
    let operand := CoreToFullSsa.operand b.params.val
    let slot := CoreToFullSsa.slot b.params.val
    let code := [
      LiftSsaExt.Block.reference (.prim ⟨.bsStartMatch, [operand input], [slot context], some 4⟩),
      test.row (operand context) (slot flag),
      .reference (.control (.condBr (operand flag) ⟨3, []⟩ ⟨4, []⟩)),
      .reference (.control (.retMany [operand yesValue])),
      .reference (.control (.retMany [operand noValue]))].toArray
    ∃ tables rows,
      LiftSsaExt.program (funIndex := none) core external = some (.extended tables rows) ∧
      LinkedFunctionRows core ∧
      ∀ pc, (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, pc⟩ = code[pc]? := by
  intro core operand slot code
  let entry := testEntry b test input context flag
  let yes := returned 1#u32 yesValue
  let no := returned 2#u32 noValue
  let fn := testFunction f b test input context flag yesValue noValue
  let link := CoreToFullSsa.programLink (funIndex := none) core
  let initRow : LiftSsaExt.Block := .reference (.prim ⟨.bsStartMatch, [operand input], [slot context], some 4⟩)
  let testRow := test.row (operand context) (slot flag)
  let branchRow : LiftSsaExt.Block := .reference (.control (.condBr (operand flag) ⟨3, []⟩ ⟨4, []⟩))
  let yesRow : LiftSsaExt.Block := .reference (.control (.retMany [operand yesValue]))
  let noRow : LiftSsaExt.Block := .reference (.control (.retMany [operand noValue]))
  have loweredStart : LiftSsaExt.instr (.ofProgram core) fn 0 entry.params.val (start input context) link =
      some initRow := rfl
  -- The test's flag is `Bool`-typed (it feeds the branch), so its result stays raw (`boxResult`).
  have raw : CoreToFullSsa.boxedFor fn [flag] = false := by
    simp only [CoreToFullSsa.boxedFor]
    rw [show fn.val_types.val[flag.val]? = some .Bool from flagBool]
  have loweredTest :
      LiftSsaExt.instr (.ofProgram core) fn 0 entry.params.val (test.instruction context flag) link =
        some testRow := by
    cases test with
    | unit size =>
      have row : LiftSsaExt.instr (.ofProgram core) fn 0 entry.params.val
          ((BitGuard.unit size).instruction context flag) link =
          some (.reference (.prim ⟨.bsEnsureAtLeast 0 size.val (CoreToFullSsa.boxedFor fn [flag]),
            [operand context], [slot flag], none⟩)) := rfl
      rw [raw] at row
      exact row
    | exact width compound =>
      have row : LiftSsaExt.instr (.ofProgram core) fn 0 entry.params.val
          ((BitGuard.exact width compound).instruction context flag) link =
          some ((liftLowering primitiveBlock) fn 0
            (LiftSsaExt.boxResult fn [flag] (.bsTestTail width.val)) [operand context] [slot flag] none none) := by
        cases compound <;> rfl
      rw [LiftSsaExt.boxResult_raw (p := .bsTestTail width.val) raw (fun _ h => by cases h)] at row
      exact row
  have rejectedTest : CoreToFullSsa.instr fn 0 entry.params.val (test.instruction context flag) link =
      none := by
    cases test with
    | unit => rfl
    | exact _ compound => cases compound <;> rfl
  have blocks : fn.blocks.val = [entry, yes, no] := rfl
  have instrs : entry.instrs.val = [start input context, test.instruction context flag] := rfl
  have rejected : CoreToFullSsa.function fn 0 (fun _ => none) link = none := by
    simp [CoreToFullSsa.function, blocks, CoreToFullSsa.block, instrs, rejectedTest]
  have loweredBranch : LiftSsaExt.termBlock fn 0 entry.params.val entry.term link =
      some branchRow := rfl
  have entryCode : (liftLowering block) (.ofProgram core) fn 0 entry.params.val link entry =
      some [initRow, testRow, branchRow] := by
    unfold_lift block
    simp [instrs, loweredStart, loweredTest, loweredBranch]
  have yesCode : (liftLowering block) (.ofProgram core) fn 0 entry.params.val link yes =
      some [yesRow] := rfl
  have noCode : (liftLowering block) (.ofProgram core) fn 0 entry.params.val link no =
      some [noRow] := rfl
  have lowered : LiftSsaExt.function (.ofProgram core) fn 0 link = some code := by
    simp [LiftSsaExt.function, blocks, entryCode, yesCode, noCode, code, initRow, testRow, branchRow, yesRow, noRow]
  have coverage (offset : Nat) (row : LiftSsaExt.Block) (fetched : code[offset]? = some row) :
      (lowerBlock row offset).isSome := by
    rcases offset with _ | _ | _ | _ | _ | offset
    · cases Option.some.inj fetched
      rfl
    · change some testRow = some row at fetched
      obtain rfl := Option.some.inj fetched
      cases test <;> rfl
    · cases Option.some.inj fetched
      rfl
    · cases Option.some.inj fetched
      rfl
    · cases Option.some.inj fetched
      rfl
    · have outside : code.size ≤ offset + 1 + 1 + 1 + 1 + 1 := by
        change 5 ≤ _
        omega
      rw [Array.getElem?_eq_none outside] at fetched
      cases fetched
  obtain ⟨tables, installed, linked, covered, installedCode⟩ :=
    singleton_extended_link (p := core) (f := fn) (external := external) rfl rejected lowered coverage
  refine ⟨tables, installed, linked, (extended_representable_iff linked).mp covered, ?_⟩
  intro pc
  change (installed fn.mod_atom.val)[pc]? = code[pc]?
  rw [installedCode]

/-- The production Boolean row and its conditional branch are kept at
distinct PC slots, and the two exits have the actual linked addresses. -/
theorem binary_unit_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (unit : U32) (input context flag aligned unaligned : ssa.ValId)
    (flagBool : f.val_types.val[flag.val]? = some .Bool) :
    let core := binaryUnitProgram p f b unit input context flag aligned unaligned
    let operand := CoreToFullSsa.operand b.params.val
    let slot := CoreToFullSsa.slot b.params.val
    ∃ tables rows,
      LiftSsaExt.program (funIndex := none) core external = some (.extended tables rows) ∧
      LinkedFunctionRows core ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 0⟩ =
        some (.reference (.prim ⟨.bsStartMatch, [operand input], [slot context], some 4⟩)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 1⟩ =
        some (.reference (.prim ⟨.bsEnsureAtLeast 0 unit.val false, [operand context], [slot flag], none⟩)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 2⟩ =
        some (.reference (.control (.condBr (operand flag) ⟨3, []⟩ ⟨4, []⟩))) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 3⟩ =
        some (.reference (.control (.retMany [operand aligned]))) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 4⟩ =
        some (.reference (.control (.retMany [operand unaligned]))) := by
  obtain ⟨tables, rows, linked, covered, atPc⟩ :=
    guarded_link p f b external (.unit unit) input context flag aligned unaligned flagBool
  exact ⟨tables, rows, linked, covered, atPc 0, atPc 1, atPc 2, atPc 3, atPc 4⟩

/-- Keep the extended tail test and both successors in the actual linked rows.
A failed start targets the mismatch return directly. -/
theorem binary_test_tail_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (width : U64) (input context flag matchesTail onMiss : ssa.ValId)
    (flagBool : f.val_types.val[flag.val]? = some .Bool) :
    let core := binaryTestTailProgram p f b width input context flag matchesTail onMiss
    let operand := CoreToFullSsa.operand b.params.val
    let slot := CoreToFullSsa.slot b.params.val
    ∃ tables rows,
      LiftSsaExt.program (funIndex := none) core external = some (.extended tables rows) ∧
      LinkedFunctionRows core ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 0⟩ =
        some (.reference (.prim ⟨.bsStartMatch, [operand input], [slot context], some 4⟩)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 1⟩ =
        some (.primitive (.bsTestTail width.val) [operand context] [slot flag] none) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 2⟩ =
        some (.reference (.control (.condBr (operand flag) ⟨3, []⟩ ⟨4, []⟩))) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 3⟩ =
        some (.reference (.control (.retMany [operand matchesTail]))) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 4⟩ =
        some (.reference (.control (.retMany [operand onMiss]))) := by
  obtain ⟨tables, rows, linked, covered, atPc⟩ :=
    guarded_link p f b external (.exact width false) input context flag matchesTail onMiss flagBool
  exact ⟨tables, rows, linked, covered, atPc 0, atPc 1, atPc 2, atPc 3, atPc 4⟩

/-- The actual BS_MATCH exact-width test feeds the Boolean branch and
preserves both successor addresses. -/
theorem binary_ensure_exactly_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (width : U64) (input context flag matchesTail onMiss : ssa.ValId)
    (flagBool : f.val_types.val[flag.val]? = some .Bool) :
    let core := binaryEnsureExactlyProgram p f b width input context flag matchesTail onMiss
    let operand := CoreToFullSsa.operand b.params.val
    let slot := CoreToFullSsa.slot b.params.val
    ∃ tables rows,
      LiftSsaExt.program (funIndex := none) core external = some (.extended tables rows) ∧
      LinkedFunctionRows core ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 0⟩ =
        some (.reference (.prim ⟨.bsStartMatch, [operand input], [slot context], some 4⟩)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 1⟩ =
        some (.primitive (.bsTestTail width.val) [operand context] [slot flag] none) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 2⟩ =
        some (.reference (.control (.condBr (operand flag) ⟨3, []⟩ ⟨4, []⟩))) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 3⟩ =
        some (.reference (.control (.retMany [operand matchesTail]))) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 4⟩ =
        some (.reference (.control (.retMany [operand onMiss]))) := by
  obtain ⟨tables, rows, linked, covered, atPc⟩ :=
    guarded_link p f b external (.exact width true) input context flag matchesTail onMiss flagBool
  exact ⟨tables, rows, linked, covered, atPc 0, atPc 1, atPc 2, atPc 3, atPc 4⟩

/-- The source BS_MATCH guard selects the same outcome as its Boolean
SSA row on a live context. Neither outcome advances the cursor. -/
theorem source_exact_guard_live {World : Type} (runtime : Runtime World) (caller : Nat)
    {proc : Process World} {address width : Nat} {ctx : MatchCtx}
    (live : proc.heap[address]? = some ctx) :
    Prim.eval runtime caller proc (.bsEnsure width none) [.matchCtx address] =
      (if ctx.remaining == width then .values [] proc
        else .failed ⟨.error, .atom atomBadarg, .nil⟩ proc) ∧
    (LiftSsaExt.Primitive.bsTestTail width).eval runtime caller proc [.matchCtx address] =
      .values [.bool (ctx.remaining == width)] proc := by
  refine ⟨?_, Prim.eval_bsTestTail_live runtime caller live⟩
  unfold Prim.eval
  dsimp only
  unfold_prim evalIndependent
  dsimp only
  unfold_prim getCtx
  dsimp only
  rw [live]
  rfl

end BeamcProofs.Sim.BeamToSsa.LiftVertical
