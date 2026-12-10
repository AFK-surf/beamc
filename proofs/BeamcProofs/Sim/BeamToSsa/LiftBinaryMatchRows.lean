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
  have notCall : BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge (.Prim dsts .BsStartMatch args (some failure)) = none := rfl
  have raw : BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure (.Prim dsts .BsStartMatch args (some failure)) = some failure := rfl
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

private inductive ReadKind where
  | integer (endian : Endian) (signed : Bool)
  | binary

private def ReadKind.kind : ReadKind → ssa.BsKind
  | .integer .. => .Integer
  | .binary => .Binary

private def ReadKind.flags : ReadKind → U32
  | .integer endian signed => matchIntegerFlags endian signed
  | .binary => 0#u32

private def ReadKind.primitive (format : ReadKind) (unit : U32) : Prim :=
  match format with
  | .integer endian signed => .bsGetInteger unit.val endian signed
  | .binary => .bsGetBinary unit.val

private theorem ReadKind.recognized (format : ReadKind) (names : List String) (unit : U32) :
    LiftSsaExt.prim names (.BsGet format.kind unit format.flags) =
      some (.reference (format.primitive unit)) := by
  cases format with
  | integer endian signed => exact match_integer_primitive names unit endian signed
  | binary => rfl

private def readMatch (unit : U32) (format : ReadKind)
    (context size result : ssa.ValId) (failure : ssa.BlockId) : ssa.SsaInstr :=
  .Prim (alloc.vec.Vec.from [result] (by scalar_tac)) (.BsGet format.kind unit format.flags)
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

private def matchEntry (b : ssa.SsaBlock) (unit : U32) (format : ReadKind)
    (input context size result : ssa.ValId) (tail : Option ssa.ValId) : ssa.SsaBlock :=
  { b with
    instrs := alloc.vec.Vec.from
      ([startMatch input context 1#u32, readMatch unit format context size result 1#u32] ++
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
    (format : ReadKind) (input context size result onMiss : ssa.ValId)
    (tail : Option ssa.ValId) : ssa.SsaFunction :=
  { f with
    blocks := alloc.vec.Vec.from
      [matchEntry b unit format input context size result tail, matchMiss onMiss] (by scalar_tac) }

private def matchProgram (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (unit : U32) (format : ReadKind) (input context size result onMiss : ssa.ValId)
    (tail : Option ssa.ValId) : ssa.SsaProgram :=
  { p with
    functions := alloc.vec.Vec.from
      [matchFunction f b unit format input context size result onMiss tail] (by scalar_tac) }

/-- A match start followed by a sized integer read. Both failures go to the
same empty-parameter CoreSSA block. -/
def binaryMatchProgram (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (unit : U32) (endian : Endian) (signed : Bool) (input context size result onMiss : ssa.ValId) :
    ssa.SsaProgram :=
  matchProgram p f b unit (.integer endian signed) input context size result onMiss none

/-- Start matching, read a sized integer, and return the remaining bitstring. -/
def binaryMatchTailProgram (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (unit : U32) (endian : Endian) (signed : Bool)
    (input context size result tail onMiss : ssa.ValId) : ssa.SsaProgram :=
  matchProgram p f b unit (.integer endian signed) input context size result onMiss (some tail)

/-- Start matching and read a binary payload with the supplied size operand. -/
def binaryPayloadProgram (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (unit : U32) (input context size result onMiss : ssa.ValId) : ssa.SsaProgram :=
  matchProgram p f b unit .binary input context size result onMiss none

private theorem match_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (unit : U32) (format : ReadKind)
    (input context size result onMiss : ssa.ValId) (tail : Option ssa.ValId) :
    let core := matchProgram p f b unit format input context size result onMiss tail
    let operand := CoreToFullSsa.operand b.params.val
    let slot := CoreToFullSsa.slot b.params.val
    let failure := 3 + tail.toList.length
    let code := ([FullSsa.Block.prim ⟨.bsStartMatch, [operand input], [slot context], some failure⟩,
      .prim ⟨format.primitive unit, [operand context, operand size],
        [slot result], some failure⟩] ++ tail.toList.map (tailRow b.params.val context) ++
      [FullSsa.Block.control (.retMany [operand (tail.getD result)]),
        FullSsa.Block.control (.retMany [operand onMiss])]).map
        LiftSsaExt.Block.reference
    ∃ tables rows,
      LiftSsaExt.program core external = some (.extended tables rows) ∧
      LinkedFunctionRows core ∧
      ∀ pc, (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, pc⟩ = code[pc]? := by
  intro core operand slot failure code
  let entry := matchEntry b unit format input context size result tail
  let miss := matchMiss onMiss
  let fn := matchFunction f b unit format input context size result onMiss tail
  let start := startMatch input context 1#u32
  let read := readMatch unit format context size result 1#u32
  let link := CoreToFullSsa.programLink core
  have found : fn.blocks.val[(1#u32 : U32).val]? = some miss := rfl
  have empty : miss.params.val = [] := rfl
  have ordinary : LiftSsaExt.handlerAt fn 1#u32 = none := rfl
  have address : CoreToFullSsa.blockPc fn 0 (1#u32 : U32).val = failure := by
    cases tail <;> rfl
  let startRow : FullSsa.Block := .prim ⟨.bsStartMatch, [operand input], [slot context], some failure⟩
  let readRow : FullSsa.Block := .prim ⟨format.primitive unit,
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
      (format.recognized core.atom_table.val unit) found empty ordinary).1
    rw [address] at translated
    exact translated
  have rejectedRead : CoreToFullSsa.instr fn 0 entry.params.val read link = none := by
    cases format <;> rfl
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
    match_link p f b external unit (.integer endian signed) input context size result onMiss none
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
    match_link p f b external unit (.integer endian signed) input context size result onMiss (some tail)
  exact ⟨tables, rows, linked, covered, atPc 0, atPc 1, atPc 2, atPc 3, atPc 4⟩

/-- The linked binary payload read receives the match context and dynamic
size. Both the match start and the read target the same ordinary failure. -/
theorem binary_payload_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (unit : U32)
    (input context size result onMiss : ssa.ValId) :
    let core := binaryPayloadProgram p f b unit input context size result onMiss
    let operand := CoreToFullSsa.operand b.params.val
    let slot := CoreToFullSsa.slot b.params.val
    ∃ tables rows,
      LiftSsaExt.program core external = some (.extended tables rows) ∧
      LinkedFunctionRows core ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 0⟩ =
        some (.reference (.prim ⟨.bsStartMatch, [operand input], [slot context], some 3⟩)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 1⟩ =
        some (.reference (.prim ⟨.bsGetBinary unit.val,
          [operand context, operand size], [slot result], some 3⟩)) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 2⟩ =
        some (.reference (.control (.retMany [operand result]))) ∧
      (LiftSsaExt.Program.extended tables rows).fetch ⟨f.mod_atom.val, 3⟩ =
        some (.reference (.control (.retMany [operand onMiss]))) := by
  obtain ⟨tables, rows, linked, covered, atPc⟩ :=
    match_link p f b external unit .binary input context size result onMiss none
  exact ⟨tables, rows, linked, covered, atPc 0, atPc 1, atPc 2, atPc 3⟩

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

/-- A sized binary read uses the supplied width, including the special
aligned remainder. Both a rejected size and a short read preserve the process. -/
theorem get_binary_live {World : Type} (runtime : Runtime World) (caller : Nat)
    {proc : Process World} {address : Nat} {ctx : MatchCtx} (unit : Nat) (size : FullVal)
    (live : proc.heap[address]? = some ctx) :
    let width : Option Nat :=
      match size with
      | .atom atomId =>
        if atomId = runtime.allAtom ∧ ctx.remaining % max 1 unit = 0 then some ctx.remaining else none
      | _ => segmentWidth size unit
    Prim.eval runtime caller proc (.bsGetBinary unit) [.matchCtx address, size] =
      match width.bind ctx.take with
      | some (bits, advanced) =>
        .values [.bitstring bits] { proc with heap := proc.heap.set! address advanced }
      | none => .failed ⟨.error, .atom atomBadarg, .nil⟩ proc := by
  unfold Prim.eval
  dsimp only
  unfold_prim evalIndependent
  dsimp only
  unfold_prim consume
  unfold_prim getCtx
  dsimp only
  rw [live]
  rfl

/-- A valid numeric size reads the exact slice and advances by its width.
An out-of-bounds read leaves the live cursor unchanged. -/
theorem get_binary_numeric {World : Type} (runtime : Runtime World) (caller : Nat)
    {proc : Process World} {address : Nat} {ctx : MatchCtx} {unit width : Nat} (size : Int)
    (live : proc.heap[address]? = some ctx) (sized : segmentWidth (.int size) unit = some width) :
    Prim.eval runtime caller proc (.bsGetBinary unit) [.matchCtx address, .int size] =
      if ctx.position + width ≤ ctx.slice.bits.length then
        .values [.bitstring ⟨(ctx.slice.bits.drop ctx.position).take width⟩]
          { proc with heap := proc.heap.set! address { ctx with position := ctx.position + width } }
      else .failed ⟨.error, .atom atomBadarg, .nil⟩ proc := by
  rw [get_binary_live runtime caller unit _ live]
  dsimp only
  rw [sized]
  by_cases fits : ctx.position + width ≤ ctx.slice.bits.length <;>
    simp [fits, MatchCtx.take, BitSlice.extract]

/-- On a live cursor, an aligned `all` read returns all remaining bits and
moves the cursor to the end. Misalignment leaves the cursor unchanged. -/
theorem get_binary_all {World : Type} (runtime : Runtime World) (caller : Nat)
    {proc : Process World} {address : Nat} {ctx : MatchCtx} (unit : Nat)
    (live : proc.heap[address]? = some ctx) (inBounds : ctx.position ≤ ctx.slice.bits.length) :
    Prim.eval runtime caller proc (.bsGetBinary unit) [.matchCtx address, .atom runtime.allAtom] =
      if ctx.remaining % max 1 unit = 0 then
        .values [.bitstring ⟨ctx.slice.bits.drop ctx.position⟩]
          { proc with heap := proc.heap.set! address { ctx with position := ctx.slice.bits.length } }
      else .failed ⟨.error, .atom atomBadarg, .nil⟩ proc := by
  have atEnd : ctx.position + ctx.remaining = ctx.slice.bits.length :=
    Nat.add_sub_of_le inBounds
  have take : ctx.take ctx.remaining =
      some (⟨ctx.slice.bits.drop ctx.position⟩, { ctx with position := ctx.slice.bits.length }) := by
    unfold MatchCtx.take BitSlice.extract
    simp only [atEnd, Nat.le_refl, ite_true, pure]
    change some (BitSlice.mk ((ctx.slice.bits.drop ctx.position).take ctx.remaining), _) = _
    rw [show ctx.remaining = (ctx.slice.bits.drop ctx.position).length by
      rw [List.length_drop]
      rfl, List.take_length]
  rw [get_binary_live runtime caller unit _ live]
  by_cases aligned : ctx.remaining % max 1 unit = 0 <;> simp [aligned, take]

private def ensureMinimum (width : U64) (unit : U32) (context flag : ssa.ValId) : ssa.SsaInstr :=
  .Prim (alloc.vec.Vec.from [flag] (by scalar_tac)) (.BsEnsureAtLeast width unit)
    (alloc.vec.Vec.from [context] (by scalar_tac)) none

private def minimumEntry (b : ssa.SsaBlock) (width : U64) (unit : U32)
    (input context flag : ssa.ValId) : ssa.SsaBlock :=
  { b with
    instrs := alloc.vec.Vec.from [startMatch input context 2#u32, ensureMinimum width unit context flag]
      (by scalar_tac)
    term := .Branch flag 1#u32 (alloc.vec.Vec.new _) 2#u32 (alloc.vec.Vec.new _) }

private def minimumRead (unit : U32) (context size result : ssa.ValId) : ssa.SsaBlock :=
  ⟨1#u32, alloc.vec.Vec.new _,
    alloc.vec.Vec.from [readMatch unit .binary context size result 2#u32] (by scalar_tac),
    .Return (alloc.vec.Vec.from [result] (by scalar_tac))⟩

private def minimumMiss (onMiss : ssa.ValId) : ssa.SsaBlock :=
  { matchMiss onMiss with id := 2#u32 }

private def minimumFunction (f : ssa.SsaFunction) (b : ssa.SsaBlock) (width : U64)
    (guardUnit readUnit : U32) (input context flag size result onMiss : ssa.ValId) : ssa.SsaFunction :=
  { f with
    blocks := alloc.vec.Vec.from
      [minimumEntry b width guardUnit input context flag, minimumRead readUnit context size result,
        minimumMiss onMiss] (by scalar_tac) }

/-- A compound match starts a context and checks its minimum width and
alignment before reaching a checked binary read. -/
def binaryEnsureAtLeastProgram (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (width : U64) (guardUnit readUnit : U32) (input context flag size result onMiss : ssa.ValId) :
    ssa.SsaProgram :=
  { p with
    functions := alloc.vec.Vec.from
      [minimumFunction f b width guardUnit readUnit input context flag size result onMiss]
      (by scalar_tac) }

/-- The real linked guard gates entry to the read. Failed start, guard or
read goes to the common failure return. -/
theorem binary_ensure_at_least_link (p : ssa.SsaProgram) (f : ssa.SsaFunction) (b : ssa.SsaBlock)
    (external : Exports) (width : U64) (guardUnit readUnit : U32)
    (input context flag size result onMiss : ssa.ValId) :
    let core := binaryEnsureAtLeastProgram p f b width guardUnit readUnit input context flag size result onMiss
    let operand := CoreToFullSsa.operand b.params.val
    let slot := CoreToFullSsa.slot b.params.val
    let code := ([FullSsa.Block.prim ⟨.bsStartMatch, [operand input], [slot context], some 5⟩,
      .prim ⟨.bsEnsureAtLeast width.val guardUnit.val false, [operand context], [slot flag], none⟩,
      .control (.condBr (operand flag) ⟨3, []⟩ ⟨5, []⟩),
      .prim ⟨.bsGetBinary readUnit.val, [operand context, operand size], [slot result], some 5⟩,
      .control (.retMany [operand result]), .control (.retMany [operand onMiss])].map
      LiftSsaExt.Block.reference).toArray
    ∃ tables rows,
      LiftSsaExt.program core external = some (.extended tables rows) ∧
      LinkedFunctionRows core ∧ rows f.mod_atom.val = code := by
  intro core operand slot code
  let entry := minimumEntry b width guardUnit input context flag
  let reader := minimumRead readUnit context size result
  let miss := minimumMiss onMiss
  let fn := minimumFunction f b width guardUnit readUnit input context flag size result onMiss
  let link := CoreToFullSsa.programLink core
  let startRow : FullSsa.Block := .prim ⟨.bsStartMatch, [operand input], [slot context], some 5⟩
  let guardRow : FullSsa.Block :=
    .prim ⟨.bsEnsureAtLeast width.val guardUnit.val false, [operand context], [slot flag], none⟩
  let branchRow : FullSsa.Block := .control (.condBr (operand flag) ⟨3, []⟩ ⟨5, []⟩)
  let readRow : FullSsa.Block :=
    .prim ⟨.bsGetBinary readUnit.val, [operand context, operand size], [slot result], some 5⟩
  let returned : FullSsa.Block := .control (.retMany [operand result])
  let missed : FullSsa.Block := .control (.retMany [operand onMiss])
  have blocks : fn.blocks.val = [entry, reader, miss] := rfl
  have readInstructions : reader.instrs.val = [readMatch readUnit .binary context size result 2#u32] := rfl
  have rejectedRead : CoreToFullSsa.instr fn 0 entry.params.val
      (readMatch readUnit .binary context size result 2#u32) link = none := rfl
  have rejected : CoreToFullSsa.function fn 0 (fun _ => none) link = none := by
    simp [CoreToFullSsa.function, blocks, CoreToFullSsa.block, readInstructions, rejectedRead]
  have entryCode : (liftLowering block) core.atom_table.val fn 0 entry.params.val link entry =
      some ([startRow, guardRow, branchRow].map LiftSsaExt.Block.reference) := rfl
  have readCode : (liftLowering block) core.atom_table.val fn 0 entry.params.val link reader =
      some ([readRow, returned].map LiftSsaExt.Block.reference) := rfl
  have missCode : (liftLowering block) core.atom_table.val fn 0 entry.params.val link miss =
      some [.reference missed] := rfl
  have lowered : LiftSsaExt.function core.atom_table.val fn 0 link = some code := by
    simp [LiftSsaExt.function, blocks, entryCode, readCode, missCode, code, startRow, guardRow,
      branchRow, readRow, returned, missed]
  have coverage (offset : Nat) (row : LiftSsaExt.Block) (fetched : code[offset]? = some row) :
      (lowerBlock row offset).isSome := by
    dsimp only [code] at fetched
    rw [List.getElem?_toArray, List.getElem?_map] at fetched
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp fetched
    rfl
  obtain ⟨tables, rows, linked, covered, installed⟩ :=
    singleton_extended_link (p := core) (f := fn) (external := external) rfl rejected lowered coverage
  exact ⟨tables, rows, linked, (extended_representable_iff linked).mp covered, installed⟩

/-- The source guard and the emitted Boolean agree on the minimum width
and on the alignment of the excess. Both outcomes retain the cursor. -/
theorem source_minimum_guard_live {World : Type} (runtime : Runtime World) (caller : Nat)
    {proc : Process World} {address width unit : Nat} {ctx : MatchCtx}
    (live : proc.heap[address]? = some ctx) :
    let enough := decide (width ≤ ctx.remaining) && ((ctx.remaining - width) % max 1 unit == 0)
    Prim.eval runtime caller proc (.bsEnsure width (some unit)) [.matchCtx address] =
      (if enough then .values [] proc else .failed ⟨.error, .atom atomBadarg, .nil⟩ proc) ∧
    Prim.eval runtime caller proc (.bsEnsureAtLeast width unit false) [.matchCtx address] =
      .values [.bool enough] proc := by
  intro enough
  refine ⟨?_, Prim.eval_bsEnsureAtLeast runtime caller false live⟩
  unfold Prim.eval
  dsimp only
  unfold_prim evalIndependent
  dsimp only
  unfold_prim getCtx
  dsimp only
  rw [live]
  rfl

/-- A passing minimum-width guard leaves enough input for any numeric read
within its bound. The read returns those bits and advances by its width. -/
theorem read_after_minimum_guard {World : Type} (runtime : Runtime World) (caller : Nat)
    {proc : Process World} {address minimum guardUnit readUnit width : Nat} {ctx : MatchCtx}
    (size : Int) (live : proc.heap[address]? = some ctx)
    (inBounds : ctx.position ≤ ctx.slice.bits.length)
    (enough : minimum ≤ ctx.remaining)
    (aligned : (ctx.remaining - minimum) % max 1 guardUnit = 0)
    (sized : segmentWidth (.int size) readUnit = some width) (within : width ≤ minimum) :
    Prim.eval runtime caller proc (.bsEnsureAtLeast minimum guardUnit false) [.matchCtx address] =
      .values [.bool true] proc ∧
    Prim.eval runtime caller proc (.bsGetBinary readUnit) [.matchCtx address, .int size] =
      .values [.bitstring ⟨(ctx.slice.bits.drop ctx.position).take width⟩]
        { proc with heap := proc.heap.set! address { ctx with position := ctx.position + width } } := by
  have fits : ctx.position + width ≤ ctx.slice.bits.length := by
    unfold MatchCtx.remaining at enough
    omega
  constructor
  · simpa [enough, aligned] using
      (Prim.eval_bsEnsureAtLeast (width := minimum) (unit := guardUnit) runtime caller false live)
  · simpa only [fits, ite_true] using get_binary_numeric runtime caller size live sized

end BeamcProofs.Sim.BeamToSsa.LiftVertical
