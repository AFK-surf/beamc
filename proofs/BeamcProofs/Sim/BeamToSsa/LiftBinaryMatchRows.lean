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

private def getTail (context result : ssa.ValId) : ssa.SsaInstr :=
  .Prim (alloc.vec.Vec.from [result] (by scalar_tac)) .BsGetTail
    (alloc.vec.Vec.from [context] (by scalar_tac)) none

private def tailRow (entry : List ssa.ValId) (context result : ssa.ValId) : FullSsa.Block :=
  .prim ⟨.bsGetTail, [CoreToFullSsa.operand entry context], [CoreToFullSsa.slot entry result], none⟩

/-- The production tail read consumes the context operand and writes a single result. -/
theorem get_tail_row (names : List String) (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (link : CoreToFullSsa.Link) (context result : ssa.ValId) :
    LiftSsaExt.instr names f base entry
      (.Prim (alloc.vec.Vec.from [result] (by scalar_tac)) .BsGetTail
        (alloc.vec.Vec.from [context] (by scalar_tac)) none) link =
      some (.reference (.prim ⟨.bsGetTail, [CoreToFullSsa.operand entry context],
        [CoreToFullSsa.slot entry result], none⟩)) := rfl

private def matchEntry (b : ssa.SsaBlock) (unit : U32) (endian : Endian) (signed : Bool)
    (input context size result : ssa.ValId) (tail : Option ssa.ValId) : ssa.SsaBlock :=
  { b with
    instrs := alloc.vec.Vec.from
      ([startMatch input context 1#u32, readMatch unit endian signed context size result 1#u32] ++
        tail.toList.map (getTail context)) (by
          cases tail
          · change 2 ≤ Usize.max
            scalar_tac
          · change 3 ≤ Usize.max
            scalar_tac)
    term := .Return (alloc.vec.Vec.from [tail.getD result] (by scalar_tac)) }

private def matchMiss (onMiss : ssa.ValId) : ssa.SsaBlock :=
  ⟨1#u32, alloc.vec.Vec.new _, alloc.vec.Vec.new _, .Return (alloc.vec.Vec.from [onMiss] (by scalar_tac))⟩

private def matchFunction (f : ssa.SsaFunction) (b : ssa.SsaBlock) (unit : U32)
    (endian : Endian) (signed : Bool) (input context size result onMiss : ssa.ValId)
    (tail : Option ssa.ValId) : ssa.SsaFunction :=
  { f with
    blocks := alloc.vec.Vec.from
      [matchEntry b unit endian signed input context size result tail, matchMiss onMiss] (by scalar_tac) }

private def matchProgram (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (unit : U32) (endian : Endian) (signed : Bool) (input context size result onMiss : ssa.ValId)
    (tail : Option ssa.ValId) : ssa.SsaProgram :=
  { p with
    functions := alloc.vec.Vec.from
      [matchFunction f b unit endian signed input context size result onMiss tail] (by scalar_tac) }

/-- A match start followed by a sized integer read. Both failures go to the
same empty-parameter CoreSSA block. -/
def binaryMatchProgram (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (unit : U32) (endian : Endian) (signed : Bool) (input context size result onMiss : ssa.ValId) :
    ssa.SsaProgram :=
  matchProgram p f b unit endian signed input context size result onMiss none

/-- Start matching, read a sized integer, and return the remaining bitstring. -/
def binaryMatchTailProgram (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (unit : U32) (endian : Endian) (signed : Bool)
    (input context size result tail onMiss : ssa.ValId) : ssa.SsaProgram :=
  matchProgram p f b unit endian signed input context size result onMiss (some tail)

private theorem match_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (unit : U32) (endian : Endian) (signed : Bool)
    (input context size result onMiss : ssa.ValId) (tail : Option ssa.ValId) :
    let core := matchProgram p f b unit endian signed input context size result onMiss tail
    let operand := CoreToFullSsa.operand b.params.val
    let slot := CoreToFullSsa.slot b.params.val
    let failure := 3 + tail.toList.length
    let code := ([FullSsa.Block.prim ⟨.bsStartMatch, [operand input], [slot context], some failure⟩,
      .prim ⟨.bsGetInteger unit.val endian signed, [operand context, operand size],
        [slot result], some failure⟩] ++ tail.toList.map (tailRow b.params.val context) ++
      [FullSsa.Block.control (.retMany [operand (tail.getD result)]),
        FullSsa.Block.control (.retMany [operand onMiss])]).map
        LiftSsaExt.Block.reference
    ∃ tables rows,
      LiftSsaExt.program core external = some (.extended tables rows) ∧
      LinkedFunctionRows core ∧
      ∀ pc, (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, pc⟩ = code[pc]? := by
  intro core operand slot failure code
  let entry := matchEntry b unit endian signed input context size result tail
  let miss := matchMiss onMiss
  let fn := matchFunction f b unit endian signed input context size result onMiss tail
  let start := startMatch input context 1#u32
  let read := readMatch unit endian signed context size result 1#u32
  let link := CoreToFullSsa.programLink core
  have found : fn.blocks.val[(1#u32 : U32).val]? = some miss := rfl
  have empty : miss.params.val = [] := rfl
  have ordinary : LiftSsaExt.handlerAt fn 1#u32 = none := rfl
  have address : CoreToFullSsa.blockPc fn 0 (1#u32 : U32).val = failure := by
    cases tail <;> rfl
  let startRow : FullSsa.Block := .prim ⟨.bsStartMatch, [operand input], [slot context], some failure⟩
  let readRow : FullSsa.Block := .prim ⟨.bsGetInteger unit.val endian signed,
    [operand context, operand size], [slot result], some failure⟩
  let returned : FullSsa.Block := .control (.retMany [operand (tail.getD result)])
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
  have entryInstrs : entry.instrs.val = [start, read] ++ tail.toList.map (getTail context) := by
    cases tail <;> rfl
  have rejected : CoreToFullSsa.function fn 0 (fun _ => none) link = none := by
    simp [CoreToFullSsa.function, blocks, CoreToFullSsa.block, entryInstrs, rejectedRead]
  have term : entry.term = .Return (alloc.vec.Vec.from [tail.getD result] (by scalar_tac)) := rfl
  have entryCode : (liftLowering block) core.atom_table.val fn 0 entry.params.val link entry =
      some (([startRow, readRow] ++ tail.toList.map (tailRow b.params.val context) ++ [returned]).map
        LiftSsaExt.Block.reference) := by
    unfold_lift block
    have lowerTail (id : ssa.ValId) :
        LiftSsaExt.instr core.atom_table.val fn 0 entry.params.val (getTail context id) link =
          some (.reference (tailRow b.params.val context id)) :=
      get_tail_row core.atom_table.val fn 0 entry.params.val link context id
    cases tail <;> simp [entryInstrs, loweredStart, loweredRead, term, lowerTail] <;> rfl
  have missCode : (liftLowering block) core.atom_table.val fn 0 entry.params.val link miss =
      some [.reference missed] := rfl
  have lowered : LiftSsaExt.function core.atom_table.val fn 0 link = some code.toArray := by
    simp [LiftSsaExt.function, blocks, entryCode, missCode, code, startRow, readRow, returned, missed,
      List.map_append, List.append_assoc]
  have coverage (offset : Nat) (row : LiftSsaExt.Block) (fetched : code.toArray[offset]? = some row) :
      (lowerBlock row offset).isSome := by
    dsimp only [code] at fetched
    rw [List.getElem?_toArray, List.getElem?_map] at fetched
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp fetched
    rfl
  obtain ⟨tables, installed, linked, covered, installedCode⟩ :=
    singleton_extended_link (p := core) (f := fn) (external := external) rfl rejected lowered coverage
  refine ⟨tables, installed, linked, (extended_representable_iff linked).mp covered, ?_⟩
  intro pc
  change (installed fn.mod_atom.val)[pc]? = _
  rw [installedCode, List.getElem?_toArray]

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
  obtain ⟨tables, rows, linked, covered, atPc⟩ :=
    match_link p f b external unit endian signed input context size result onMiss none
  exact ⟨tables, rows, linked, covered, atPc 0, atPc 1, atPc 2, atPc 3⟩

/-- The tail row uses the same context operand as the integer row.
Both match failures bypass the tail read and go to PC 4. -/
theorem binary_match_tail_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (unit : U32) (endian : Endian) (signed : Bool)
    (input context size result tail onMiss : ssa.ValId) :
    let core := binaryMatchTailProgram p f b unit endian signed input context size result tail onMiss
    let operand := CoreToFullSsa.operand b.params.val
    let slot := CoreToFullSsa.slot b.params.val
    ∃ tables rows,
      LiftSsaExt.program core external = some (.extended tables rows) ∧
      LinkedFunctionRows core ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 0⟩ =
        some (.reference (.prim ⟨.bsStartMatch, [operand input], [slot context], some 4⟩)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 1⟩ =
        some (.reference (.prim ⟨.bsGetInteger unit.val endian signed,
          [operand context, operand size], [slot result], some 4⟩)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 2⟩ =
        some (.reference (.prim ⟨.bsGetTail, [operand context], [slot tail], none⟩)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 3⟩ =
        some (.reference (.control (.retMany [operand tail]))) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 4⟩ =
        some (.reference (.control (.retMany [operand onMiss]))) := by
  obtain ⟨tables, rows, linked, covered, atPc⟩ :=
    match_link p f b external unit endian signed input context size result onMiss (some tail)
  exact ⟨tables, rows, linked, covered, atPc 0, atPc 1, atPc 2, atPc 3, atPc 4⟩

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

/-- Reading the remaining bitstring leaves a live context and its process unchanged. -/
theorem get_tail_live {World : Type} (runtime : Runtime World) (caller : Nat)
    {proc : Process World} {address : Nat} {ctx : MatchCtx}
    (live : proc.heap[address]? = some ctx) :
    Prim.eval runtime caller proc .bsGetTail [.matchCtx address] =
      .values [.bitstring ⟨ctx.slice.bits.drop ctx.position⟩] proc := by
  unfold Prim.eval
  dsimp only
  unfold_prim evalIndependent
  dsimp only
  unfold_prim getCtx
  dsimp only
  rw [live]
  rfl

/-- After a successful integer read, the tail is exactly the input after the
consumed width. Reading it leaves the updated match context available. -/
theorem get_tail_after_integer {World : Type} (runtime : Runtime World) (caller : Nat)
    (proc : Process World) (slice : BitSlice) (size : FullVal) (unit width : Nat)
    (endian : Endian) (signed : Bool) {part : BitSlice} {advanced : MatchCtx}
    (sized : segmentWidth size unit = some width)
    (taken : (MatchCtx.mk slice 0).take width = some (part, advanced)) :
    let address := proc.heap.size
    let started := { proc with heap := proc.heap.push ⟨slice, 0⟩ }
    let next := { started with heap := started.heap.set! address advanced }
    Prim.eval runtime caller started (.bsGetInteger unit endian signed) [.matchCtx address, size] =
      .values [.int (part.integer endian signed)] next ∧
    Prim.eval runtime caller next .bsGetTail [.matchCtx address] =
      .values [.bitstring ⟨slice.bits.drop width⟩] next := by
  intro address started next
  have read := (match_start_read runtime caller proc slice size unit endian signed).2
  dsimp only at read
  rw [sized] at read
  simp only [Option.bind_some, taken] at read
  refine ⟨read, ?_⟩
  have live : next.heap[address]? = some advanced := by
    simp [next, started, address, Array.set!]
  obtain ⟨pos, original⟩ := MatchCtx.take_position taken
  have tail := get_tail_live runtime caller live
  simpa only [pos, original, Nat.zero_add] using tail

end BeamcProofs.Sim.BeamToSsa.LiftVertical
