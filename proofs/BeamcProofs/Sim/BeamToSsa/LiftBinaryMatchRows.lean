import BeamcProofs.Sim.BeamToSsa.LiftBinaryReadRows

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

/-- Both match-start opcodes with a label use this CoreSSA primitive.
The ordinary failure edge is resolved in the enclosing function. -/
theorem start_match_row {f : ssa.SsaFunction} {names : List String} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {dsts args : alloc.vec.Vec ssa.ValId} {failure : ssa.BlockId} {target : ssa.SsaBlock}
    (found : f.blocks.val[failure.val]? = some target) (empty : target.params.val = [])
    (ordinary : LiftSsaExt.handlerAt f failure = none) :
    LiftSsaExt.instr names f base entry (.Prim dsts .BsStartMatch args (some failure)) link =
      some (.reference (.prim ⟨.bsStartMatch, args.val.map (CoreToFullSsa.operand entry),
        dsts.val.map (CoreToFullSsa.slot entry), some (CoreToFullSsa.blockPc f base failure.val)⟩)) := by
  have next := LiftSsaExt.continuation_some (base := base) found empty
  have noHandler : LiftSsaExt.exceptionTarget f base failure = none := by
    simp [LiftSsaExt.exceptionTarget, ordinary]
  have notCall : (liftLowering callEdge) (.Prim dsts .BsStartMatch args (some failure)) = none := rfl
  have raw : (liftLowering rawFailure) (.Prim dsts .BsStartMatch args (some failure)) = some failure := rfl
  simp only [LiftSsaExt.instr, notCall, CoreToFullSsa.instr, CoreToFullSsa.prim, next, raw]
  unfold_lift primitiveBlock
  simp [noHandler]

/-- The explicit endianness and signedness bits used by integer matching. -/
def matchIntegerFlags : Endian → Bool → U32
  | .big, false => 0#u32
  | .little, false => 2#u32
  | .big, true => 4#u32
  | .little, true => 6#u32

theorem match_integer_primitive (names : List String) (unit : U32) (endian : Endian)
    (signed : Bool) :
    LiftSsaExt.prim names (.BsGet .Integer unit (matchIntegerFlags endian signed)) =
      some (.reference (.bsGetInteger unit.val endian signed)) := by
  cases endian <;> cases signed <;> rfl

private def startMatch (input context : ssa.ValId) (failure : ssa.BlockId) : ssa.SsaInstr :=
  .Prim (alloc.vec.Vec.from [context] (by scalar_tac)) .BsStartMatch
    (alloc.vec.Vec.from [input] (by scalar_tac)) (some failure)

private def readMatch (unit : U32) (endian : Endian) (signed : Bool)
    (context size result : ssa.ValId) (failure : ssa.BlockId) : ssa.SsaInstr :=
  .Prim (alloc.vec.Vec.from [result] (by scalar_tac)) (.BsGet .Integer unit (matchIntegerFlags endian signed))
    (alloc.vec.Vec.from [context, size] (by scalar_tac)) (some failure)

private def matchEntry (b : ssa.SsaBlock) (unit : U32) (endian : Endian) (signed : Bool)
    (input context size result : ssa.ValId) : ssa.SsaBlock :=
  { b with
    instrs := alloc.vec.Vec.from
      [startMatch input context 1#u32, readMatch unit endian signed context size result 1#u32] (by scalar_tac)
    term := .Return (alloc.vec.Vec.from [result] (by scalar_tac)) }

private def matchMiss (onMiss : ssa.ValId) : ssa.SsaBlock :=
  ⟨1#u32, alloc.vec.Vec.new _, alloc.vec.Vec.new _, .Return (alloc.vec.Vec.from [onMiss] (by scalar_tac))⟩

private def matchFunction (f : ssa.SsaFunction) (b : ssa.SsaBlock) (unit : U32)
    (endian : Endian) (signed : Bool) (input context size result onMiss : ssa.ValId) : ssa.SsaFunction :=
  { f with
    blocks := alloc.vec.Vec.from
      [matchEntry b unit endian signed input context size result, matchMiss onMiss] (by scalar_tac) }

/-- A match start followed by a sized integer read. Both failures go to the
same empty-parameter CoreSSA block. -/
def binaryMatchProgram (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (unit : U32) (endian : Endian) (signed : Bool) (input context size result onMiss : ssa.ValId) :
    ssa.SsaProgram :=
  { p with
    functions := alloc.vec.Vec.from
      [matchFunction f b unit endian signed input context size result onMiss] (by scalar_tac) }

/-- The actual extended linker installs the context write, the read of that
SSA operand and dynamic width, and both exits at their computed PCs. -/
theorem binary_match_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (unit : U32) (endian : Endian) (signed : Bool)
    (input context size result onMiss : ssa.ValId) :
    let core := binaryMatchProgram p f b unit endian signed input context size result onMiss
    let operand := CoreToFullSsa.operand b.params.val
    let slot := CoreToFullSsa.slot b.params.val
    ∃ tables rows,
      LiftSsaExt.program core external = some (.extended tables rows) ∧
      LinkedFunctionRows core ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 0⟩ =
        some (.reference (.prim ⟨.bsStartMatch, [operand input], [slot context], some 3⟩)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 1⟩ =
        some (.reference (.prim ⟨.bsGetInteger unit.val endian signed,
          [operand context, operand size], [slot result], some 3⟩)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 2⟩ =
        some (.reference (.control (.retMany [operand result]))) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 3⟩ =
        some (.reference (.control (.retMany [operand onMiss]))) := by
  intro core operand slot
  let entry := matchEntry b unit endian signed input context size result
  let miss := matchMiss onMiss
  let fn := matchFunction f b unit endian signed input context size result onMiss
  let start := startMatch input context 1#u32
  let read := readMatch unit endian signed context size result 1#u32
  let link := CoreToFullSsa.programLink core
  have found : fn.blocks.val[(1#u32 : U32).val]? = some miss := rfl
  have empty : miss.params.val = [] := rfl
  have ordinary : LiftSsaExt.handlerAt fn 1#u32 = none := rfl
  have address : CoreToFullSsa.blockPc fn 0 (1#u32 : U32).val = 3 := rfl
  let startRow : FullSsa.Block := .prim ⟨.bsStartMatch, [operand input], [slot context], some 3⟩
  let readRow : FullSsa.Block := .prim ⟨.bsGetInteger unit.val endian signed,
    [operand context, operand size], [slot result], some 3⟩
  let returned : FullSsa.Block := .control (.retMany [operand result])
  let missed : FullSsa.Block := .control (.retMany [operand onMiss])
  have loweredStart : LiftSsaExt.instr core.atom_table.val fn 0 entry.params.val start link =
      some (.reference startRow) := by
    have translated := start_match_row (names := core.atom_table.val) (link := link)
      (base := 0) (entry := entry.params.val)
      (dsts := alloc.vec.Vec.from [context] (by scalar_tac))
      (args := alloc.vec.Vec.from [input] (by scalar_tac)) found empty ordinary
    rw [address] at translated
    exact translated
  have loweredRead : LiftSsaExt.instr core.atom_table.val fn 0 entry.params.val read link =
      some (.reference readRow) := by
    have translated := (bit_read_row (pc := 1) (base := 0) (entry := entry.params.val)
      (link := link) (dsts := alloc.vec.Vec.from [result] (by scalar_tac))
      (args := alloc.vec.Vec.from [context, size] (by scalar_tac))
      (match_integer_primitive core.atom_table.val unit endian signed) found empty ordinary).1
    rw [address] at translated
    exact translated
  have rejectedRead : CoreToFullSsa.instr fn 0 entry.params.val read link = none := rfl
  have blocks : fn.blocks.val = [entry, miss] := rfl
  have entryInstrs : entry.instrs.val = [start, read] := rfl
  have rejected : CoreToFullSsa.function fn 0 (fun _ => none) link = none := by
    simp [CoreToFullSsa.function, blocks, CoreToFullSsa.block, entryInstrs, rejectedRead]
  have entryCode : (liftLowering block) core.atom_table.val fn 0 entry.params.val link entry =
      some [.reference startRow, .reference readRow, .reference returned] := by
    unfold_lift block
    simp [entryInstrs, loweredStart, loweredRead]
    rfl
  have missCode : (liftLowering block) core.atom_table.val fn 0 entry.params.val link miss =
      some [.reference missed] := rfl
  let code := ([startRow, readRow, returned, missed].map LiftSsaExt.Block.reference).toArray
  have lowered : LiftSsaExt.function core.atom_table.val fn 0 link = some code := by
    simp [LiftSsaExt.function, blocks, entryCode, missCode, code]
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
    atPc 0, atPc 1, atPc 2, atPc 3⟩

local macro "unfold_prim " field:ident : tactic =>
  let actual := mkIdent (mkPrivateNameCore `BeamcProofs.Spec.FullPrim
    (`BeamcProofs.Spec ++ field.getId))
  `(tactic| unfold $actual:ident)

/-- Starting on a bitstring creates a fresh zero-position cursor. Reading a
dynamic integer from it writes the advanced context only on success. -/
theorem match_start_read {World : Type} (runtime : Runtime World) (caller : Nat)
    (proc : Process World) (slice : BitSlice) (size : FullVal) (unit : Nat)
    (endian : Endian) (signed : Bool) :
    let address := proc.heap.size
    let ctx : MatchCtx := ⟨slice, 0⟩
    let started := { proc with heap := proc.heap.push ctx }
    Prim.eval runtime caller proc .bsStartMatch [.bitstring slice] =
      .values [.matchCtx address] started ∧
    Prim.eval runtime caller started (.bsGetInteger unit endian signed) [.matchCtx address, size] =
      match (segmentWidth size unit).bind ctx.take with
      | some (bits, advanced) =>
        .values [.int (bits.integer endian signed)] { started with heap := started.heap.set! address advanced }
      | none => .failed ⟨.error, .atom atomBadarg, .nil⟩ started := by
  intro address ctx started
  have atStart : started.heap[address]? = some ctx := by simp [started, address]
  refine ⟨rfl, ?_⟩
  unfold Prim.eval
  dsimp only
  unfold_prim evalIndependent
  dsimp only
  unfold_prim consume
  unfold_prim getCtx
  dsimp only
  rw [atStart]
  rfl

end BeamcProofs.Sim.BeamToSsa.LiftVertical
