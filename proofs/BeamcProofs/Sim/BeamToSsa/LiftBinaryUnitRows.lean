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

private def unitTest (unit : U32) (context flag : ssa.ValId) : ssa.SsaInstr :=
  .Prim (alloc.vec.Vec.from [flag] (by scalar_tac)) (.BsTestUnit unit)
    (alloc.vec.Vec.from [context] (by scalar_tac)) none

private def testEntry (b : ssa.SsaBlock) (unit : U32) (input context flag : ssa.ValId) : ssa.SsaBlock :=
  { b with
    instrs := alloc.vec.Vec.from [start input context, unitTest unit context flag] (by scalar_tac)
    term := .Branch flag 1#u32 (alloc.vec.Vec.new _) 2#u32 (alloc.vec.Vec.new _) }

private def returned (id : U32) (value : ssa.ValId) : ssa.SsaBlock :=
  ⟨id, alloc.vec.Vec.new _, alloc.vec.Vec.new _, .Return (alloc.vec.Vec.from [value] (by scalar_tac))⟩

private def testFunction (f : ssa.SsaFunction) (b : ssa.SsaBlock) (unit : U32)
    (input context flag aligned unaligned : ssa.ValId) : ssa.SsaFunction :=
  { f with
    blocks := alloc.vec.Vec.from
      [testEntry b unit input context flag, returned 1#u32 aligned, returned 2#u32 unaligned]
      (by scalar_tac) }

/-- Start a live match context, test its remaining-bit alignment, and branch.
A failed start reaches the failure return before the unit row can run. -/
def binaryUnitProgram (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (unit : U32) (input context flag aligned unaligned : ssa.ValId) : ssa.SsaProgram :=
  { p with
    functions := alloc.vec.Vec.from [testFunction f b unit input context flag aligned unaligned] (by scalar_tac) }

/-- The production Boolean row and its conditional branch are kept at
distinct PC slots, and the two exits have the actual linked addresses. -/
theorem binary_unit_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (unit : U32) (input context flag aligned unaligned : ssa.ValId) :
    let core := binaryUnitProgram p f b unit input context flag aligned unaligned
    let operand := CoreToFullSsa.operand b.params.val
    let slot := CoreToFullSsa.slot b.params.val
    ∃ tables rows,
      LiftSsaExt.program core external = some (.extended tables rows) ∧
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
  intro core operand slot
  let entry := testEntry b unit input context flag
  let yes := returned 1#u32 aligned
  let no := returned 2#u32 unaligned
  let fn := testFunction f b unit input context flag aligned unaligned
  let link := CoreToFullSsa.programLink core
  let initRow : FullSsa.Block := .prim ⟨.bsStartMatch, [operand input], [slot context], some 4⟩
  let testRow : FullSsa.Block :=
    .prim ⟨.bsEnsureAtLeast 0 unit.val false, [operand context], [slot flag], none⟩
  let branchRow : FullSsa.Block := .control (.condBr (operand flag) ⟨3, []⟩ ⟨4, []⟩)
  let yesRow : FullSsa.Block := .control (.retMany [operand aligned])
  let noRow : FullSsa.Block := .control (.retMany [operand unaligned])
  have loweredStart : LiftSsaExt.instr core.atom_table.val fn 0 entry.params.val (start input context) link =
      some (.reference initRow) := rfl
  have loweredTest :
      LiftSsaExt.instr core.atom_table.val fn 0 entry.params.val (unitTest unit context flag) link =
        some (.reference testRow) := rfl
  have rejectedTest : CoreToFullSsa.instr fn 0 entry.params.val (unitTest unit context flag) link =
      none := rfl
  have blocks : fn.blocks.val = [entry, yes, no] := rfl
  have instrs : entry.instrs.val = [start input context, unitTest unit context flag] := rfl
  have rejected : CoreToFullSsa.function fn 0 (fun _ => none) link = none := by
    simp [CoreToFullSsa.function, blocks, CoreToFullSsa.block, instrs, rejectedTest]
  have loweredBranch : LiftSsaExt.termBlock fn 0 entry.params.val entry.term link =
      some (.reference branchRow) := rfl
  have entryCode : (liftLowering block) core.atom_table.val fn 0 entry.params.val link entry =
      some ([initRow, testRow, branchRow].map LiftSsaExt.Block.reference) := by
    unfold_lift block
    simp [instrs, loweredStart, loweredTest, loweredBranch]
  have yesCode : (liftLowering block) core.atom_table.val fn 0 entry.params.val link yes =
      some [.reference yesRow] := rfl
  have noCode : (liftLowering block) core.atom_table.val fn 0 entry.params.val link no =
      some [.reference noRow] := rfl
  let code := ([initRow, testRow, branchRow, yesRow, noRow].map LiftSsaExt.Block.reference).toArray
  have lowered : LiftSsaExt.function core.atom_table.val fn 0 link = some code := by
    simp [LiftSsaExt.function, blocks, entryCode, yesCode, noCode, code]
  have coverage (offset : Nat) (row : LiftSsaExt.Block) (fetched : code[offset]? = some row) :
      (lowerBlock row offset).isSome := by
    dsimp only [code] at fetched
    rw [List.getElem?_toArray, List.getElem?_map] at fetched
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp fetched
    rfl
  obtain ⟨tables, installed, linked, covered, installedCode⟩ :=
    singleton_extended_link (p := core) (f := fn) (external := external) rfl rejected lowered coverage
  have atPc (pc : Nat) : (LiftSsaExt.Program.extended tables installed).fetch ⟨f.mod_atom.val, pc⟩ =
      code[pc]? := by
    change (installed fn.mod_atom.val)[pc]? = code[pc]?
    rw [installedCode]
  exact ⟨tables, installed, linked, (extended_representable_iff linked).mp covered,
    atPc 0, atPc 1, atPc 2, atPc 3, atPc 4⟩

end BeamcProofs.Sim.BeamToSsa.LiftVertical
