import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftHop.BsMatchTry
import BeamcProofs.Top.LiftHandlerLanding
import BeamcProofs.Sim.BeamToSsa.LiftBinaryFlags
import BeamcProofs.Top.NarrowRegisters
import BeamcProofs.Top.LiftAtomSite
import BeamcProofs.Sim.BeamToSsa.LiftCaughtAtHead

/-!
G4-bsmatch: the pieces of the reference lowering of one `bs_match` command, read back
(`bsMatchPiece_*`), the source step of a lowered `exec` (`exec_next_cases`), and the positions of a
command's operands in the lifter's command list (`drop_at`). The dispatch of a piece's step over
the command kinds builds on these.
-/

set_option maxHeartbeats 2000000

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std beamc_core beam
open Spec FullMachine

open private MatchCommand MatchCommand.ensure MatchCommand.get MatchCommand.skip MatchCommand.tail
  MatchCommand.equal from BeamcProofs.Frontend.DecodeInstructions
open private lowerMatchCommand matchContextSlot bitsFlags from BeamcProofs.Frontend.DecodeInstructions

/-- A lowered `ensure_*` command tests the snapshot and fails to the instruction's label. -/
theorem bsMatchPiece_ensure {ctx : Context} {fail : Option Nat} {width : Nat} {unit : Option Nat}
    {lowered : FullBeam.Instr} (run : bsMatchPiece ctx fail (MatchCommand.ensure width unit) = some lowered) :
    lowered = .exec (.bsEnsure width unit) [.reg 2048] [] fail := by
  simp only [bsMatchPiece, lowerMatchCommand, matchContextSlot, Option.some.injEq] at run
  exact run.symm

/-- A lowered `=:=` command matches the big-endian literal on the snapshot and fails to the
instruction's label. -/
theorem bsMatchPiece_equal {ctx : Context} {fail : Option Nat} {width value : Nat}
    {lowered : FullBeam.Instr} (run : bsMatchPiece ctx fail (MatchCommand.equal width value) = some lowered) :
    lowered = .exec (.bsMatchBits (BitSlice.encodeInteger .big width value)) [.reg 2048] [] fail := by
  simp only [bsMatchPiece, lowerMatchCommand, matchContextSlot, Option.some.injEq] at run
  exact run.symm

/-- A lowered `skip` command skips on the snapshot by the decoded size, with no fail label. -/
theorem bsMatchPiece_skip {ctx : Context} {fail : Option Nat} {size : BeamArg}
    {lowered : FullBeam.Instr} (run : bsMatchPiece ctx fail (MatchCommand.skip size) = some lowered) :
    ∃ src, ctx.src size = some src ∧ lowered = .exec (.bsSkip 1) [.reg 2048, src] [] := by
  simp only [bsMatchPiece, lowerMatchCommand, matchContextSlot, Option.pure_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨src, found, rfl⟩ := run
  exact ⟨src, found, rfl⟩

/-- A lowered `get_tail` command reads the snapshot's tail into the decoded register. -/
theorem bsMatchPiece_tail {ctx : Context} {fail : Option Nat} {dst : BeamArg}
    {lowered : FullBeam.Instr} (run : bsMatchPiece ctx fail (MatchCommand.tail dst) = some lowered) :
    ∃ d, register dst = some d ∧ lowered = .exec .bsGetTail [.reg 2048] [d] := by
  simp only [bsMatchPiece, lowerMatchCommand, matchContextSlot, Option.pure_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨d, found, rfl⟩ := run
  exact ⟨d, found, rfl⟩

/-- A lowered `binary` command reads the snapshot by the decoded size into the decoded register. -/
theorem bsMatchPiece_binary {ctx : Context} {fail : Option Nat} {flags size dst : BeamArg} {unit : Nat}
    {lowered : FullBeam.Instr}
    (run : bsMatchPiece ctx fail (MatchCommand.get true flags size unit dst) = some lowered) :
    ∃ src d, ctx.src size = some src ∧ register dst = some d ∧
      lowered = .exec (.bsGetBinary unit) [.reg 2048, src] [d] := by
  simp only [bsMatchPiece, lowerMatchCommand, matchContextSlot, Option.pure_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq, if_true] at run
  obtain ⟨_, _, src, found, d, decoded, rfl⟩ := run
  exact ⟨src, d, found, decoded, rfl⟩

/-- A lowered `integer` command reads the snapshot by the decoded size, with the byte order and
signedness of the decoded flags, into the decoded register. -/
theorem bsMatchPiece_integer {ctx : Context} {fail : Option Nat} {flags size dst : BeamArg} {unit : Nat}
    {lowered : FullBeam.Instr}
    (run : bsMatchPiece ctx fail (MatchCommand.get false flags size unit dst) = some lowered) :
    ∃ endian signed src d, bitsFlags ctx flags = some (endian, signed) ∧ ctx.src size = some src ∧
      register dst = some d ∧ lowered = .exec (.bsGetInteger unit endian signed) [.reg 2048, src] [d] := by
  simp only [bsMatchPiece, lowerMatchCommand, matchContextSlot, Option.pure_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨⟨endian, signed⟩, flagsOk, src, found, d, decoded, rfl⟩ := run
  exact ⟨endian, signed, src, d, flagsOk, found, decoded, by simp⟩

end BeamcProofs.Frontend

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine

/-- **The continuing step of a lowered `exec`.** It read every operand and the primitive either
returned values that the destinations take, or failed. -/
theorem exec_next_cases {World : Type} (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (s : State World) {P : Prim} {srcs : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
    {tr : Trace} {s' : State World}
    (fetched : source.fetch s.frame.point = some (.reference (.exec P srcs dsts fail)))
    (step : LiftGuard.sourceStep runtime source s = .next tr s') :
    ∃ values, srcs.mapM (FullBeam.Src.read s.frame.regs) = some values ∧
      ((∃ results process left regs, P.eval runtime s.currentModule s.process values =
          .values results process left ∧ s.frame.regs.writeMany dsts results = some regs) ∨
        ∃ exc process left, P.eval runtime s.currentModule s.process values = .failed exc process left) := by
  rw [LiftGuard.source_fetch_reference runtime source s fetched] at step
  simp only [FullBeam.exec] at step
  cases read : srcs.mapM (FullBeam.Src.read s.frame.regs) with
  | none => simp [read] at step
  | some values =>
    refine ⟨values, rfl, ?_⟩
    simp only [read] at step
    cases eval : P.eval runtime s.currentModule s.process values with
    | malformed => simp [eval] at step
    | values results process left =>
      simp only [eval] at step
      cases written : s.frame.regs.writeMany dsts results with
      | none => simp [written] at step
      | some regs => exact .inl ⟨results, process, left, regs, rfl, written⟩
    | failed exc process left => exact .inr ⟨exc, process, left, rfl⟩

/-- Reading the snapshot and one operand. -/
theorem read_snapshot_two {regs : RegFile} {src : FullBeam.Src} {values : List FullVal}
    (read : [FullBeam.Src.reg 2048, src].mapM (FullBeam.Src.read regs) = some values) :
    ∃ context x, regs 2048 = some context ∧ src.read regs = some x ∧ values = [context, x] := by
  have snapshot : FullBeam.Src.read regs (.reg 2048) = regs 2048 := rfl
  rw [List.mapM_cons, List.mapM_cons, List.mapM_nil, snapshot] at read
  cases h1 : regs 2048 with
  | none => simp [h1] at read
  | some context =>
    cases h2 : src.read regs with
    | none => simp [h1, h2] at read
    | some x =>
      simp [h1, h2] at read
      exact ⟨context, x, rfl, rfl, read.symm⟩

/-- Reading the snapshot alone. -/
theorem read_snapshot_one {regs : RegFile} {values : List FullVal}
    (read : [FullBeam.Src.reg 2048].mapM (FullBeam.Src.read regs) = some values) :
    ∃ context, regs 2048 = some context ∧ values = [context] := by
  have snapshot : FullBeam.Src.read regs (.reg 2048) = regs 2048 := rfl
  rw [List.mapM_cons, List.mapM_nil, snapshot] at read
  cases h1 : regs 2048 with
  | none => simp [h1] at read
  | some context =>
    simp [h1] at read
    exact ⟨context, rfl, read.symm⟩

/-- One destination takes exactly one result. -/
theorem writes_one {regs updated : RegFile} {d : Nat} {results : List FullVal}
    (written : regs.writeMany [d] results = some updated) : ∃ value, results = [value] := by
  cases results with
  | nil => simp [RegFile.writeMany] at written
  | cons v vs =>
    cases vs with
    | nil => exact ⟨v, rfl⟩
    | cons w ws => simp [RegFile.writeMany] at written

/-- No destination takes no result. -/
theorem writes_none {regs updated : RegFile} {results : List FullVal}
    (written : regs.writeMany [] results = some updated) : results = [] := by
  cases results with
  | nil => rfl
  | cons v vs => simp [RegFile.writeMany] at written

/-- The operands of the command at a cursor: the list from the cursor is the command. -/
theorem drop_at {α : Type} {l : List α} {n : Nat} {x : α} {rest : List α} (dropped : l.drop n = x :: rest)
    (j : Nat) : l[n + j]? = (x :: rest)[j]? := by
  rw [← dropped, List.getElem?_drop]

open BeamcCore.Lift.ssa.lift (FnLift)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Sim.BeamToSsa.LiftLiteral (ensure_least_test ensure_exactly_test equal_test binary_parts
  integer_parts skip_parts)

/-- A decoded destination register is below the snapshot slot. -/
theorem operand_register_below {r : LiftFrame.Register} {d : Nat}
    (decoded : Frontend.register r.operand = some d) : d < 2048 := by
  cases r with
  | x index =>
    simp only [LiftFrame.Register.operand, Frontend.register] at decoded
    split at decoded
    · cases decoded; omega
    · cases decoded
  | y index =>
    simp only [LiftFrame.Register.operand, Frontend.register] at decoded
    split at decoded
    · cases decoded; omega
    · cases decoded

/-- `prim1` appends one value type and a row instruction: the literal nodes stay. -/
theorem prim1_kept {state after : FnLift} {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {ty : ssa.ValType} {fail : Option ssa.BlockId} {id : ssa.ValId}
    (run : FnLift.prim1 state op args ty fail = ok (id, after)) :
    state.val_types.val <+: after.val_types.val ∧ after.new_lits = state.new_lits := by
  have types := BeamcProofs.Top.LiftB0Test.prim1_types run
  refine ⟨by rw [types]; exact List.prefix_append _ _, ?_⟩
  unfold FnLift.prim1 at run
  obtain ⟨⟨dst, allocated⟩, fresh, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨instruction, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨emitted, emitRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨emittedEq, _⟩ := LiftLiteral.emit_fields emitRun
  unfold FnLift.new_val at fresh
  obtain ⟨types', pushed, fresh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp fresh
  obtain ⟨_, _, fresh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp fresh
  simp only [lift, bind_ok] at fresh
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fresh)
  have lits := congrArg FnLift.new_lits emittedEq
  exact lits

/-- `prim0` changes only the rows. -/
theorem prim0_frame {state after : FnLift} {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {fail : Option ssa.BlockId} (run : FnLift.prim0 state op args fail = ok after) : after = { state with blocks := after.blocks } := by
  unfold FnLift.prim0 at run
  simp only [ssa.lift.effect_primitive, bind_ok] at run
  exact (LiftLiteral.emit_fields run).1

/-- A register write keeps the value types and the literal nodes. -/
theorem write_kept {state next : FnLift} {input : BeamcCore.Lift.ssa.lift.LiftInput} {a : beam.BeamArg}
    {v : ssa.ValId} {index : Usize} (run : FnLift.write state input a v index = ok (.Ok (), next)) :
    state.val_types = next.val_types ∧ state.new_lits = next.new_lits := by
  have frame := BeamcProofs.Top.LiftB0MapSite.write_frame run
  exact ⟨(congrArg FnLift.val_types frame).symm, (congrArg FnLift.new_lits frame).symm⟩

/-- **What a command's operand read keeps** (`read_prefix`'s `litsKept` / `typesKept` / `valuesFit`):
the read's state reaches the command's final state through a primitive that only appends (and a
write), and that final state is a prefix of the installed function's (`command_kept`). -/
theorem kept_of_next {state st afterPrim next : FnLift} {input : BeamcCore.Lift.ssa.lift.LiftInput}
    {arg : beam.BeamArg} {index : Usize} {v : ssa.ValId} {fnTypes : List ssa.ValType} {lits : List ssa.LitNode}
    (final : next.val_types.val <+: fnTypes ∧ next.new_lits.val <+: lits ∧ fnTypes.length < 2 ^ 32)
    (readRun : FnLift.read state input arg index = ok (.Ok v, st))
    (toPrim : st.val_types.val <+: afterPrim.val_types.val ∧ afterPrim.new_lits = st.new_lits)
    (toNext : afterPrim.val_types = next.val_types ∧ afterPrim.new_lits = next.new_lits) :
    ∀ {v' : ssa.ValId} {st' : FnLift}, FnLift.read state input arg index = ok (.Ok v', st') →
      st'.new_lits.val <+: lits ∧ st'.val_types.val.length < 2 ^ 32 ∧
      ∀ (id : ssa.ValId) (ty : ssa.ValType), st'.val_types.val[id.val]? = some ty → fnTypes[id.val]? = some ty := by
  intro v' st' run
  rw [readRun] at run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨typesNext, litsNext, small⟩ := final
  have typesAll : st.val_types.val <+: fnTypes := toPrim.1.trans (by rw [toNext.1]; exact typesNext)
  refine ⟨by rw [← toPrim.2, toNext.2]; exact litsNext, Nat.lt_of_le_of_lt typesAll.length_le small, ?_⟩
  intro id ty found
  obtain ⟨suffix, whole⟩ := typesAll
  rw [← whole, List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]
  exact found

open BeamcProofs.Top.LiftHopGeneric in
/-- **A command's final state is a prefix of the function's**: the rest of the command loop only
grows it (`BsMatchCommands.grows`), and the dispatch's final state is a prefix of the installed
function's (`dispatch_kept`). -/
theorem MatchPiecePlacement.command_kept {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) {stop : Usize}
    (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop) (within : piece.site.bytecode < stop)
    {k' : Usize} {next : FnLift}
    (commandRun : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next)) :
    next.val_types.val <+: piece.site.fn.val_types.val ∧
      next.new_lits.val <+: piece.site.lifted.emitted.new_lits.val ∧
      piece.site.fn.val_types.val.length < 2 ^ 32 := by
  obtain ⟨k'', next', after, r, k, commandRun', rest, _, dispatch⟩ := piece.next_command stopAt within
  rw [commandRun] at commandRun'
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective commandRun')
  have grown := rest.grows
  obtain ⟨types, lits⟩ := dispatch_kept piece.site.lifted piece.site.emission piece.site.active stopAt within dispatch
  refine ⟨grown.types.trans types, grown.lits.trans lits, ?_⟩
  rw [piece.site.lifted.types]
  exact piece.site.lifted.fits.1

/-- A result primitive and its write only grow the emission. -/
theorem prim1_write_grows {state afterPrim next : FnLift} {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {ty : ssa.ValType} {fail : Option ssa.BlockId} {dst : ssa.ValId} {input : BeamcCore.Lift.ssa.lift.LiftInput}
    {dstArg : beam.BeamArg} {index : Usize}
    (primRun : FnLift.prim1 state op args ty fail = ok (dst, afterPrim))
    (writeRun : FnLift.write afterPrim input dstArg dst index = ok (.Ok (), next)) :
    LiftEmissionGrowth.Grows state next :=
  LiftEmissionGrowth.grows_of_keeps fun _ held => by
    obtain ⟨named, kept, _⟩ := LiftEmissionGrowth.Worker.prim1 _ _ _ _ _ held _ primRun
    exact (LiftEmissionGrowth.Worker.write _ _ _ _ _ kept named _ writeRun).1

/-- An effect primitive only grows the emission. -/
theorem prim0_grows {state next : FnLift} {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {fail : Option ssa.BlockId} (run : FnLift.prim0 state op args fail = ok next) :
    LiftEmissionGrowth.Grows state next :=
  LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.prim0 _ _ _ _ held _ run).1

/-- The piece's state grew from the instruction start's: the context read, then the earlier
commands. -/
theorem MatchPiecePlacement.grows {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) : LiftEmissionGrowth.Grows piece.site.state piece.state :=
  (read_grows piece.contextRead).trans piece.emitted.grows

/-- An operand read keeps the label table. -/
theorem read_labels {state st : FnLift} {input : BeamcCore.Lift.ssa.lift.LiftInput} {arg : beam.BeamArg}
    {index : Usize} {v : ssa.ValId} (run : FnLift.read state input arg index = ok (.Ok v, st)) :
    st.label_block = state.label_block := by
  have b := LiftBoundsFields.Worker.read _ _ _ _ _ run
  simp only [LiftBoundsFields.effectTable, Prod.mk.injEq] at b
  exact b.2.2.1

/-- With the lifter's handler stack nonempty and nothing caught, the source frame has a handler. -/
theorem MatchPiecePlacement.source_handler {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) (nonempty : piece.state.hstack.val ≠ []) (uncaught : s.caught = none) :
    ∃ (handler : Handler) (outer : List Handler), s.handlers = handler :: outer := by
  have rows := piece.handlers.1
  cases hs : s.handlers with
  | nil =>
    exfalso
    rw [hs, uncaught] at rows
    simp at rows
    exact nonempty rows
  | cons handler outer => exact ⟨handler, outer, rfl⟩

open BeamcProofs.Top.LiftHopGeneric in
/-- **`EdgeLandsFrom` at a piece** (`exc_edge_landing_at`): for a lifter state `st` that grew from the
piece's, keeps its registers, handler stack, label table and cursor, and whose `exc_edge` state grows into the
command's final state, the edge's row fits, and once reached is retained and named by a handler that
meets the source's innermost one. The function end is `FramePlacement.fi_end`. -/
theorem MatchPiecePlacement.edge_lands_from {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram}
    [ProgOf core] {real : RealLift core} {program : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real program folded) (codeFits : F0CodeFits real)
    {s t : Frame} (piece : MatchPiecePlacement core s t)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    {handler : Handler} {outer : List Handler} (active : s.handlers = handler :: outer)
    (uncaught : s.caught = none)
    {k' : Usize} {next : FnLift}
    (commandRun : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next))
    {st : FnLift} (grownSt : LiftEmissionGrowth.Grows piece.state st) (stRegs : st.regs = piece.state.regs)
    (stStack : st.hstack = piece.state.hstack) (stLabels : st.label_block = piece.state.label_block)
    (stCur : st.cur = some piece.current)
    (toNext : ∀ {st' : FnLift} {raw : ssa.BlockId},
      FnLift.exc_edge st piece.site.lifted.input piece.site.bytecode = ok (.Ok (some raw), st') →
      LiftEmissionGrowth.Grows st' next) :
    piece.EdgeLandsFrom program st handler := by
  intro st' raw excRun
  obtain ⟨k'', next', after, r, k, commandRun', rest, _, dispatch⟩ := piece.next_command stopAt within
  rw [commandRun] at commandRun'
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective commandRun')
  obtain ⟨index, _, emission⟩ :=
    piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt within dispatch
  have grown : LiftEmissionGrowth.Grows st' after := (toNext excRun).trans rest.grows
  have rowsFit := piece.site.lifted.rows
  have none32 : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
  have toEmitted := (grown.rows.trans (piece.site.lifted.emitsIn_retained emission)).length_le
  have stToExc := exc_edge_rows excRun
  obtain ⟨typesNext, _, small⟩ := piece.command_kept stopAt within commandRun
  have typesLe := ((toNext excRun).types.trans typesNext).length_le
  refine ⟨by omega, by omega, fun reached => ?_⟩
  have tables := piece.tables
  have agree : FrameHandlersAgree piece.site.context piece.site.state s t := by
    have h := piece.handlers
    unfold FrameHandlersAgree at h ⊢
    rw [← tables.2.2.2.2.2]
    exact h
  have currentIn : piece.current.val < st.blocks.val.length := by
    have := (List.getElem?_eq_some_iff.mp piece.prefixAt).1
    have := grownSt.rows.length_le
    omega
  obtain ⟨dense, target, rank, found, kind, rAt⟩ :=
    exc_edge_landing_at setting codeFits piece.site excRun (piece.grows.trans grownSt)
      (stStack.trans tables.2.2.2.2.2) (stLabels.trans tables.1) stCur currentIn grown emission reached agree
      active uncaught
  refine ⟨rAt, fun dense' rank' => ⟨target, ?_, fun outer' active' tgt tgtMod registers => ⟨kind, ?_⟩⟩⟩
  · have same : dense' = dense := UScalar.eq_of_val_eq (by rw [rank', rank])
    rw [same]
    exact found
  obtain rfl := (List.cons.inj (active.symm.trans active')).2
  have grownSite := piece.grows.trans grownSt
  have edged : LiftEmissionGrowth.Grows st st' := LiftEmissionGrowth.grows_of_keeps fun _ held =>
    (LiftEmissionGrowth.Worker.exc_edge _ _ _ held _ excRun).1
  have edgedTypes := edged.types.length_le
  have sized : LiftFrame.RegistersSized st := by
    have w := piece.registerWidth
    unfold LiftFrame.RegistersSized at w ⊢
    rw [stRegs, grownSt.lay]
    exact w
  obtain ⟨dense', target', rank', found', _, lands⟩ :=
    exc_edge_handler_lands setting codeFits piece.site (src := s) (tgt := { t with regs := tgt.regs }) excRun grownSite
      (stStack.trans tables.2.2.2.2.2) (stLabels.trans tables.1) grownSite.params grownSite.lay stCur currentIn grown
      emission reached ((congrArg Point.modAtom piece.sourcePoint).trans piece.site.sourceMod)
      (congrArg Point.modAtom piece.targetPc) (registers.transport (by rw [stRegs]) grownSt.lay) sized
      (fun i id bound => lt_of_lt_of_le (piece.bindingsBelow i id (by rw [← stRegs]; exact bound))
        grownSt.types.length_le) (by omega) agree active uncaught
  obtain rfl : dense = dense' := UScalar.eq_of_val_eq (by rw [rank', rank])
  rw [found] at found'
  obtain rfl := Option.some.inj found'
  exact lands.of_same rfl rfl tgtMod rfl

/-- A `bs_match` size flag is `0` (#1039): `bs_match` sizes are words, so the lifter gives no
default size there (`default = none`); a literal `all` / `undefined` is a compile error, not a
flag. -/
theorem size_flag_none {state : FnLift} {input : BeamcCore.Lift.ssa.lift.LiftInput} {a : beam.BeamArg}
    {idx : Usize} {sf : U32}
    (run : FnLift.bs_default_size_flag state input a none idx = ok (.Ok sf)) : sf = 0#u32 := by
  unfold FnLift.bs_default_size_flag at run
  obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  split at run
  · obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    dsimp only at run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    · obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
      split at run
      · obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
        cases Result.ok_injective run
      · exact (core.result.Result.Ok.inj (Result.ok_injective run)).symm
  · exact (core.result.Result.Ok.inj (Result.ok_injective run)).symm

/-- Or-ing the size flag keeps the low flag bits. -/
theorem or_size_low {w sf : U32} (size : sf.val = 0 ∨ sf.val = 256) {k : Nat} (low : k < 8) :
    (w ||| sf).val.testBit k = w.val.testBit k := by
  rw [UScalar.val_or, Nat.testBit_or]
  rcases size with h | h <;> rw [h]
  · simp
  · rw [show (256 : Nat) = 2 ^ 8 by norm_num, Nat.testBit_two_pow]
    simp only [Bool.or_eq_left_iff_imp, decide_eq_true_eq]
    omega

open private bitsFlags from BeamcProofs.Frontend.DecodeInstructions in
/-- **An `integer` command's flags**: an immediate word or `[]` gives the source decoder's byte
order and signedness (C3's `bs_flags_unsigned` / `bs_flags_nil`), and the size flag leaves both. -/
theorem integer_flags_agree {state : FnLift} {input : BeamcCore.Lift.ssa.lift.LiftInput} {ctx : Frontend.Context}
    {at' : Usize} {flagsArg sizeArg : beam.BeamArg} {endian : Endian} {signed : Bool} {flags sizeFlag : U32}
    (literal : ∀ i, flagsArg ≠ .LiteralRef i) (decoded : bitsFlags ctx flagsArg = some (endian, signed))
    (flagsRun : FnLift.bs_flags state input flagsArg at' = ok (.Ok flags))
    (sizeRun : FnLift.bs_default_size_flag state input sizeArg none at' = ok (.Ok sizeFlag)) :
    CoreToFullSsa.flagEndian (flags ||| sizeFlag) = endian ∧ (flags ||| sizeFlag).val.testBit 2 = signed := by
  have word : ∃ w : U32, FnLift.bs_flags state input flagsArg at' = ok (.Ok w) ∧
      CoreToFullSsa.flagEndian w = endian ∧ w.val.testBit 2 = signed := by
    cases flagsArg with
    | Unsigned v => exact LiftBinaryFlags.bs_flags_unsigned state input ctx at' decoded
    | Nil => exact LiftBinaryFlags.bs_flags_nil state input ctx at' decoded
    | LiteralRef i => exact absurd rfl (literal i)
    | _ => simp [bitsFlags] at decoded
  obtain ⟨w, run, endianW, signedW⟩ := word
  cases Result.ok_injective (run.symm.trans flagsRun)
  have size : sizeFlag.val = 0 ∨ sizeFlag.val = 256 := .inl (by rw [size_flag_none sizeRun]; rfl)
  rw [LiftBinaryEvalAgree.flagEndian_eq] at endianW ⊢
  rw [or_size_low size (by omega : 1 < 8), or_size_low size (by omega : 4 < 8),
    or_size_low size (by omega : 2 < 8)]
  exact ⟨endianW, signedW⟩


/-- A nonempty command slice comes from an operand list. -/
theorem list_of_items {a : beam.BeamArg} {l : Slice beam.BeamArg}
    (run : BeamcCore.Lift.ssa.lift.list_of a = ok l) (nonempty : l.val ≠ []) :
    ∃ items : alloc.vec.Vec beam.BeamArg, a = .List items ∧ l.val = items.val := by
  cases a with
  | List items =>
    refine ⟨items, rfl, ?_⟩
    simp only [BeamcCore.Lift.ssa.lift.list_of] at run
    rw [← Result.ok_injective run]
    exact BeamcProofs.Ssa.deref_val _
  | _ =>
    simp only [BeamcCore.Lift.ssa.lift.list_of] at run
    obtain rfl := (Result.ok_injective run).symm
    exact (nonempty rfl).elim

open BeamcProofs.Top.LiftHopGeneric in
/-- **Every register in the command list is inside the layout** (`RegistersBelow` on the
instruction's operand list). -/
theorem MatchPiecePlacement.command_registers (registersAll : BeamcProofs.Top.LiftHopGeneric.RegistersBelow)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {program : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real program folded)
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop) :
    ∀ (j : Nat) (a : beam.BeamArg), piece.commands.val[j]? = some a → RegisterItemBelow piece.state.lay a := by
  intro j a found
  have nonempty : piece.commands.val ≠ [] := by
    intro empty
    have := piece.pending
    rw [empty] at this
    simp at this
  obtain ⟨items, listArg, sameItems⟩ := list_of_items piece.commandList nonempty
  have below := registersAll runtime core real program folded ⟨piece.sourceStart, s.stack, s.process⟩
    ⟨piece.targetStart, t.stack, t.process⟩ piece.instruction setting piece.site stop stopAt within
    piece.fetched piece.commandsArg (by rw [piece.arguments]; simp)
  rw [listArg] at below
  simp only [RegisterBelow] at below
  have member : a ∈ items.val := by
    rw [← sameItems]
    exact List.mem_of_getElem? found
  rw [(piece.tables).2.2.2.2.1]
  exact below a member

/-- A size operand inside the layout is in range for the read. -/
theorem arg_in_range_of_item {state : FnLift} {a : beam.BeamArg}
    (below : BeamcProofs.Top.LiftHopGeneric.RegisterItemBelow state.lay a) :
    BeamcProofs.Top.LiftReadPrefix.ArgInRange state a := by
  cases a <;> first | exact below | trivial

/-- **A decoded destination register** inside the layout, with the X area no wider than the
reference X window (`M1-X-NARROW`): a lifter register, in range and unaliased. -/
theorem destination_register {state : FnLift} {a : beam.BeamArg} {d : Nat}
    (below : BeamcProofs.Top.LiftHopGeneric.RegisterItemBelow state.lay a)
    (decoded : Frontend.register a = some d) (plain : ∀ r isY ty, a ≠ .TypedReg r isY ty)
    (xNarrow : state.lay.nx.val ≤ 1024) :
    ∃ r : LiftFrame.Register, a = r.operand ∧ d = r.beamSlot ∧ r.inRange state ∧ r.unaliased state := by
  cases a with
  | XReg i =>
    simp only [Frontend.register] at decoded
    split at decoded
    · rename_i small
      cases decoded
      refine ⟨.x i, rfl, rfl, below, ?_⟩
      simp only [LiftFrame.Register.unaliased]
      omega
    · cases decoded
  | YReg i =>
    simp only [Frontend.register] at decoded
    split at decoded
    · rename_i small
      cases decoded
      refine ⟨.y i, rfl, rfl, below, ?_⟩
      simp only [LiftFrame.Register.unaliased]
      omega
    · cases decoded
  | TypedReg r isY ty => exact absurd rfl (plain r isY ty)
  | _ => simp [Frontend.register] at decoded

/-- The rows a command leaves are prefixes of the installed rows (the rest of the command loop and
the dispatch only append, `emitsIn_retained`). -/
theorem MatchPiecePlacement.command_rows {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) {stop : Usize}
    (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop) (within : piece.site.bytecode < stop)
    {k' : Usize} {next : FnLift}
    (commandRun : FnLift.lift_bs_match_command piece.state piece.site.lifted.input piece.commands piece.cursor
      piece.context piece.fail piece.site.bytecode = ok (.Ok k', next)) :
    ∀ row, next.blocks.val[piece.current.val]? = some row → row.instrs.val <+: piece.original.instrs.val := by
  intro row rowAt
  obtain ⟨k'', next', after, r, k, commandRun', rest, _, dispatch⟩ := piece.next_command stopAt within
  rw [commandRun] at commandRun'
  obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective commandRun')
  obtain ⟨index, _, emission⟩ :=
    piece.site.lifted.emitsIn_successor piece.site.emission piece.site.active stopAt within dispatch
  obtain ⟨mid, midAt, _, rowMid⟩ := rest.grows.rows.1 _ _ rowAt
  obtain ⟨final, finalAt, _, midFinal⟩ := (piece.site.lifted.emitsIn_retained emission).1 _ _ midAt
  obtain rfl := Option.some.inj (piece.originalAt.symm.trans finalAt)
  exact rowMid.trans midFinal

/-- A test whose row the lifter emitted fails to a real label: `target` resolves it, and
`block_of_label` rejects label 0. -/
theorem test_fail_nonzero {state after : FnLift} {input : BeamcCore.Lift.ssa.lift.LiftInput} {op : ssa.PrimOp}
    {args : alloc.vec.Vec ssa.ValId} {label : U32} {index : Usize}
    (run : FnLift.test state input op args label index = ok (.Ok (), after)) : label ≠ 0#u32 := by
  intro zero
  unfold FnLift.test FnLift.branch_on at run
  obtain ⟨⟨c, s1⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨r, targetRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok val =>
    unfold FnLift.target at targetRun
    obtain ⟨r2, blockRun, rest⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp targetRun
    cases r2 with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
    | Ok t =>
      unfold FnLift.block_of_label at blockRun
      rw [if_pos zero] at blockRun
      obtain ⟨_, _, blockRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp blockRun
      cases Result.ok_injective blockRun

/-- The piece's fail label is the decoded one: a nonzero label resolves to its source PC. -/
theorem MatchPiecePlacement.fail_pc {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) (nonzero : piece.fail ≠ 0#u32) {f : Option Nat}
    (failed : piece.site.context.failTarget piece.failArg = some f) :
    ∃ failure, f = some failure ∧ piece.site.context.pc piece.fail.val = some failure := by
  have labelled := piece.failLabel
  cases arg : piece.failArg with
  | Label v =>
    rw [arg] at labelled failed
    simp only [BeamcCore.Lift.ssa.lift.label_of] at labelled
    obtain rfl : v = piece.fail := Result.ok_injective labelled
    have : piece.fail.val ≠ 0 := fun zero => nonzero (UScalar.eq_of_val_eq (by simpa using zero))
    simp only [Frontend.Context.failTarget, if_neg this] at failed
    obtain ⟨failure, found, rfl⟩ := Option.map_eq_some_iff.mp failed
    exact ⟨failure, rfl, found⟩
  | _ => rw [arg] at failed; simp [Frontend.Context.failTarget] at failed

open BeamcProofs.Top.LiftHopGeneric BeamcProofs.Top.LiftReadPrefix in
open private MatchCommand MatchCommand.ensure MatchCommand.get MatchCommand.skip MatchCommand.tail
  MatchCommand.equal from BeamcProofs.Frontend.DecodeInstructions in
open private bitsFlags from BeamcProofs.Frontend.DecodeInstructions in
/-- **A piece's step, over the command kinds.** The source's piece is the lowering of the command
under the cursor (`source_command`); each kind is its own piece step. The remaining premises are
facts about the placed instruction: its fail label, the width of its lowering, its operand
registers and sizes, its flag words, and a failed read into a handler. -/
theorem MatchPiecePlacement.command_step (piecesDecode : PlacementPieces)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {program : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real program folded)
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : piece.site.state.bend.val[piece.site.block.val]? = some stop)
    (within : piece.site.bytecode < stop)
    (failLands : piece.FailLands program)
    (lastPc : ∀ (i : U32) (nm : String), piece.commands.val[piece.cursor.val]? = some (.Atom i) →
      piece.site.lifted.input.m.atoms.val[i.val]? = some nm →
      piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
        piece.cursor.val + 1 + Frontend.bsCmdWidth nm < piece.commands.val.length)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (registersAll : BeamcProofs.Top.LiftHopGeneric.RegistersBelow) (xNarrow : piece.site.state.lay.nx.val ≤ 1024)
    (dstPlain : ∀ (dstArg : beam.BeamArg) (r : U32) (isY : Bool) (ty : U32),
      (piece.commands.val[piece.cursor.val + 3]? = some dstArg ∨
        piece.commands.val[piece.cursor.val + 5]? = some dstArg) → dstArg ≠ .TypedReg r isY ty)
    (literalFlags : ∀ (flagsArg sizeArg : beam.BeamArg) (endian : Endian) (signed : Bool) (flags sizeFlag : U32),
      (∃ i, flagsArg = .LiteralRef i) →
      bitsFlags piece.site.context flagsArg = some (endian, signed) →
      FnLift.bs_flags piece.state piece.site.lifted.input flagsArg piece.site.bytecode = ok (.Ok flags) →
      FnLift.bs_default_size_flag piece.state piece.site.lifted.input sizeArg none piece.site.bytecode = ok (.Ok sizeFlag) →
      CoreToFullSsa.flagEndian (flags ||| sizeFlag) = endian ∧ (flags ||| sizeFlag).val.testBit 2 = signed)
    (codeFits : F0CodeFits real)
    (uncaught : piece.state.hstack.val ≠ [] → s.frame.caught = none)
    (saved : List.Forall₂ (SavedFramesAgree core program) s.stack t.stack)
    (processes : { s.process with reds := 0 } = { t.process with reds := 0 }) :
    ∀ tr s', LiftGuard.sourceStep runtime folded s = .next tr s' →
      ∃ raw t', ObservedSteps core runtime folded program s t tr raw s' t' ∧
        LocalSpan folded (LiftSsaExt.step runtime program) s s' t raw t' ∧ StatesAgree core program s' t' ∧
        SpanWidth none (LiftSsaExt.step runtime program) t raw t' := by
  intro tr s' step
  have regs := piece.command_registers registersAll setting stopAt within
  have sizes : ∀ sizeArg, (piece.commands.val[piece.cursor.val + 1]? = some sizeArg ∨
      piece.commands.val[piece.cursor.val + 3]? = some sizeArg) → ArgInRange piece.state sizeArg :=
    fun a h => arg_in_range_of_item (h.elim (regs _ a) (regs _ a))
  have dstPlaced : ∀ (dstArg : beam.BeamArg) (d : Nat), (piece.commands.val[piece.cursor.val + 3]? = some dstArg ∨
      piece.commands.val[piece.cursor.val + 5]? = some dstArg) → Frontend.register dstArg = some d →
      ∃ r : LiftFrame.Register, dstArg = r.operand ∧ d = r.beamSlot ∧ r.inRange piece.state ∧
        r.unaliased piece.state :=
    fun dstArg d h decoded => destination_register (h.elim (regs _ dstArg) (regs _ dstArg)) decoded
      (fun r isY ty => dstPlain dstArg r isY ty h) (by rw [(piece.tables).2.2.2.2.1]; exact xNarrow)
  obtain ⟨fail, c, cs, lowered, instruction, failed, decodedCmds, lowerRun, fetched, image⟩ :=
    piece.source_command piecesDecode setting
  obtain ⟨i, nm, rest, dropped, named, _, _, _, args⟩ := Frontend.bsMatchCommands_cons decodedCmds
  have at_ := drop_at dropped
  have tagAt : piece.commands.val[piece.cursor.val]? = some (.Atom i) := by simpa using at_ 0
  obtain ⟨k', next, _, _, _, commandRun, _, _, _⟩ := piece.next_command stopAt within
  have last := lastPc i nm tagAt named
  have projected := setting.links
  cases c with
  | ensure width unit =>
    have loweredEq := Frontend.bsMatchPiece_ensure lowerRun
    cases unit with
    | some unit =>
      obtain ⟨rfl, w, u, tail, rfl, rfl, rfl⟩ := args
      have sizeAt : piece.commands.val[piece.cursor.val + 1]? = some (.Unsigned w) := by simpa using at_ 1
      have unitAt : piece.commands.val[piece.cursor.val + 2]? = some (.Unsigned u) := by simpa using at_ 2
      obtain ⟨testRun, kEq, _⟩ := ensure_least_test tagAt named sizeAt unitAt commandRun
      obtain ⟨failure, rfl, failAt⟩ := piece.fail_pc (test_fail_nonzero testRun) failed
      have sourceAt := fetched
      rw [image, loweredEq] at sourceAt
      simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
        LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords] at sourceAt
      exact piece.ensure_least_step projected unique fits stopAt within commandRun tagAt named sizeAt unitAt
        sourceAt failAt failLands
        (by rcases last with h | h
            · exact .inl h
            · right; simp [Frontend.bsCmdWidth] at h; omega) saved processes tr s' step
    | none =>
      obtain ⟨rfl, w, tail, rfl, rfl⟩ := args
      have sizeAt : piece.commands.val[piece.cursor.val + 1]? = some (.Unsigned w) := by simpa using at_ 1
      obtain ⟨testRun, kEq⟩ := ensure_exactly_test tagAt named sizeAt commandRun
      obtain ⟨failure, rfl, failAt⟩ := piece.fail_pc (test_fail_nonzero testRun) failed
      have sourceAt := fetched
      rw [image, loweredEq] at sourceAt
      simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
        LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords] at sourceAt
      exact piece.ensure_exactly_step projected unique fits stopAt within commandRun tagAt named sizeAt
        sourceAt failAt failLands
        (by rcases last with h | h
            · exact .inl h
            · right; simp [Frontend.bsCmdWidth] at h; omega) saved processes tr s' step
  | equal width value =>
    have loweredEq := Frontend.bsMatchPiece_equal lowerRun
    obtain ⟨rfl, a, w, v, tail, rfl, rfl, rfl, small⟩ := args
    have bitsAt : piece.commands.val[piece.cursor.val + 2]? = some (.Unsigned w) := by simpa using at_ 2
    have valueAt : piece.commands.val[piece.cursor.val + 3]? = some (.Unsigned v) := by simpa using at_ 3
    obtain ⟨testRun, kEq⟩ := equal_test tagAt named bitsAt valueAt small commandRun
    obtain ⟨failure, rfl, failAt⟩ := piece.fail_pc (test_fail_nonzero testRun) failed
    have sourceAt := fetched
    rw [image, loweredEq] at sourceAt
    simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
      LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords] at sourceAt
    exact piece.equal_step projected unique fits stopAt within commandRun tagAt named bitsAt valueAt small
      sourceAt failAt failLands
      (by rcases last with h | h
          · exact .inl h
          · right; simp [Frontend.bsCmdWidth] at h; omega) saved processes tr s' step
  | skip size =>
    obtain ⟨src, decoded, loweredEq⟩ := Frontend.bsMatchPiece_skip lowerRun
    have sourceAt := fetched
    rw [image, loweredEq] at sourceAt
    simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
      LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords] at sourceAt
    obtain ⟨rfl, tail, rfl⟩ := args
    by_cases empty : piece.state.hstack.val = []
    swap
    · obtain ⟨handler, outer, sourceActive⟩ := piece.source_handler empty (uncaught empty)
      have sizeAt : piece.commands.val[piece.cursor.val + 1]? = some size := by simpa using at_ 1
      obtain ⟨values, read, outcome⟩ := exec_next_cases runtime folded s sourceAt step
      obtain ⟨context, x, contextAt, sizeValue, rfl⟩ := read_snapshot_two read
      rcases outcome with ⟨results, p, left, regs, eval, written⟩ | ⟨exc, p, left, eval⟩
      · obtain rfl := writes_none written
        have inRange := sizes size (.inl sizeAt)
        obtain ⟨_, afterRead, afterExc, exc', _, readRun, excRun, _, primRun, _⟩ := skip_parts tagAt named sizeAt commandRun
        obtain ⟨raw, rfl⟩ := LiftExcEdge.exc_edge_some
          (by rw [(BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.2.2.1]; exact empty) excRun
        have lands : piece.EdgeLands program size handler := by
          intro v' st' readRun'
          rw [readRun] at readRun'
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective readRun')
          exact piece.edge_lands_from setting codeFits stopAt within sourceActive (uncaught empty) commandRun
            (read_grows readRun) (BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.1
            (BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.2.2.1 (read_labels readRun)
            ((BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.1.trans piece.active)
            (fun excRun' => by
              rw [excRun] at excRun'
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective excRun')
              exact prim0_grows primRun)
        obtain ⟨blocksFit, _, _⟩ := lands readRun excRun
        obtain ⟨_, litsExc, typesExc, _⟩ := LiftExcEdge.exc_edge_frame excRun blocksFit
        have nextEq := prim0_frame primRun
        have kept : ∀ {v' : ssa.ValId} {st' : FnLift},
            FnLift.read piece.state piece.site.lifted.input size piece.site.bytecode = ok (.Ok v', st') →
            st'.new_lits.val <+: piece.site.lifted.emitted.new_lits.val ∧ st'.val_types.val.length < 2 ^ 32 ∧
            ∀ (id : ssa.ValId) (ty : ssa.ValType), st'.val_types.val[id.val]? = some ty →
              piece.site.fn.val_types.val[id.val]? = some ty :=
          kept_of_next (piece.command_kept stopAt within commandRun) readRun
          ⟨typesExc, litsExc⟩ ⟨(congrArg FnLift.val_types nextEq).symm, (congrArg FnLift.new_lits nextEq).symm⟩
        exact piece.skip_caught_step projected unique fits stopAt within empty tagAt named sizeAt decoded sizeValue
          contextAt inRange linked kept lands sourceAt eval processes saved
          (by rcases last with h | h
              · exact .inl h
              · right; simp [Frontend.bsCmdWidth] at h; omega) tr s' step
      · have inRange := sizes size (.inl sizeAt)
        obtain ⟨_, afterRead, afterExc, exc', _, readRun, excRun, _, primRun, _⟩ := skip_parts tagAt named sizeAt commandRun
        obtain ⟨raw, rfl⟩ := LiftExcEdge.exc_edge_some
          (by rw [(BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.2.2.1]; exact empty) excRun
        have lands : piece.EdgeLands program size handler := by
          intro v' st' readRun'
          rw [readRun] at readRun'
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective readRun')
          exact piece.edge_lands_from setting codeFits stopAt within sourceActive (uncaught empty) commandRun
            (read_grows readRun) (BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.1
            (BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.2.2.1 (read_labels readRun)
            ((BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.1.trans piece.active)
            (fun excRun' => by
              rw [excRun] at excRun'
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective excRun')
              exact prim0_grows primRun)
        obtain ⟨blocksFit, _, _⟩ := lands readRun excRun
        obtain ⟨_, litsExc, typesExc, _⟩ := LiftExcEdge.exc_edge_frame excRun blocksFit
        have nextEq := prim0_frame primRun
        obtain ⟨litsKept, _, typesKept⟩ := kept_of_next (piece.command_kept stopAt within commandRun) readRun
          ⟨typesExc, litsExc⟩ ⟨(congrArg FnLift.val_types nextEq).symm, (congrArg FnLift.new_lits nextEq).symm⟩ readRun
        exact piece.read_skip_fail_caught projected unique fits readRun excRun primRun
          (piece.command_rows stopAt within commandRun) decoded sizeValue contextAt inRange linked litsKept typesKept
          sourceActive lands sourceAt eval processes saved tr s' step
    have sizeAt : piece.commands.val[piece.cursor.val + 1]? = some size := by simpa using at_ 1
    obtain ⟨values, read, outcome⟩ := exec_next_cases runtime folded s sourceAt step
    obtain ⟨context, x, contextAt, sizeValue, rfl⟩ := read_snapshot_two read
    rcases outcome with ⟨results, p, left, regs, eval, written⟩ | ⟨exc, p, left, eval⟩
    · obtain rfl := writes_none written
      have inRange := sizes size (.inl sizeAt)
      obtain ⟨_, afterRead, afterExc, exc', _, readRun, excRun, _, primRun, _⟩ := skip_parts tagAt named sizeAt commandRun
      obtain ⟨rfl, rfl⟩ := LiftLiteral.exc_edge_none
        (by rw [(BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.2.2.1]; exact empty) excRun
      have nextEq := prim0_frame primRun
      have kept : ∀ {v' : ssa.ValId} {st' : FnLift},
          FnLift.read piece.state piece.site.lifted.input size piece.site.bytecode = ok (.Ok v', st') →
          st'.new_lits.val <+: piece.site.lifted.emitted.new_lits.val ∧ st'.val_types.val.length < 2 ^ 32 ∧
          ∀ (id : ssa.ValId) (ty : ssa.ValType), st'.val_types.val[id.val]? = some ty →
            piece.site.fn.val_types.val[id.val]? = some ty :=
        kept_of_next (piece.command_kept stopAt within commandRun) readRun
        ⟨List.prefix_rfl, rfl⟩ ⟨(congrArg FnLift.val_types nextEq).symm, (congrArg FnLift.new_lits nextEq).symm⟩
      exact piece.skip_step projected unique fits stopAt within empty tagAt named sizeAt decoded sizeValue contextAt
        inRange linked kept sourceAt eval processes saved
        (by rcases last with h | h
            · exact .inl h
            · right; simp [Frontend.bsCmdWidth] at h; omega) tr s' step
    · have inRange := sizes size (.inl sizeAt)
      obtain ⟨_, afterRead, afterExc, exc', _, readRun, excRun, _, primRun, _⟩ := skip_parts tagAt named sizeAt commandRun
      obtain ⟨rfl, rfl⟩ := LiftLiteral.exc_edge_none
        (by rw [(BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.2.2.1]; exact empty) excRun
      have nextEq := prim0_frame primRun
      obtain ⟨litsKept, valuesFit, typesKept⟩ := kept_of_next (piece.command_kept stopAt within commandRun) readRun
        ⟨List.prefix_rfl, rfl⟩ ⟨(congrArg FnLift.val_types nextEq).symm, (congrArg FnLift.new_lits nextEq).symm⟩ readRun
      exact (piece.read_skip_fail projected unique fits empty readRun primRun
        (piece.command_rows stopAt within commandRun) decoded sizeValue contextAt inRange linked litsKept typesKept
        valuesFit sourceAt eval processes).continues saved tr s' step
  | tail dst =>
    obtain ⟨d, dstOk, loweredEq⟩ := Frontend.bsMatchPiece_tail lowerRun
    have sourceAt := fetched
    rw [image, loweredEq] at sourceAt
    simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
      LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords] at sourceAt
    obtain ⟨rfl, a, b, tail, rfl⟩ := args
    by_cases empty : piece.state.hstack.val = []
    swap
    · obtain ⟨handler, outer, sourceActive⟩ := piece.source_handler empty (uncaught empty)
      have dstAt : piece.commands.val[piece.cursor.val + 3]? = some dst := by simpa using at_ 3
      obtain ⟨_, _, _, _, excRunT, primRunT, writeRunT, _⟩ := LiftLiteral.tail_parts tagAt named dstAt commandRun
      have landsTail : piece.EdgeLandsFrom program piece.state handler :=
        piece.edge_lands_from setting codeFits stopAt within sourceActive (uncaught empty) commandRun
          (LiftEmissionGrowth.Grows.refl _) rfl rfl rfl piece.active
          (fun excRun' => by
            rw [excRunT] at excRun'
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective excRun')
            exact prim1_write_grows primRunT writeRunT)
      obtain ⟨values, read, outcome⟩ := exec_next_cases runtime folded s sourceAt step
      obtain ⟨context, contextAt, rfl⟩ := read_snapshot_one read
      rcases outcome with ⟨results, p, left, regs, eval, written⟩ | ⟨exc, p, left, eval⟩
      · obtain ⟨value, rfl⟩ := writes_one written
        obtain ⟨r, dstIs, slotIs, dstRange, aliasFree⟩ := dstPlaced dst d (.inl dstAt) dstOk
        have notSnapshot : d ≠ 2048 := by
          have := operand_register_below (dstIs ▸ dstOk)
          omega
        exact piece.tail_caught_step projected unique fits stopAt within empty tagAt named dstAt landsTail
          sourceAt contextAt eval processes saved dstIs slotIs dstRange aliasFree notSnapshot
          (by rcases last with h | h
              · exact .inl h
              · right; simp [Frontend.bsCmdWidth] at h; omega) tr s' step
      · exact piece.tail_fail_caught projected unique fits stopAt within empty tagAt named dstAt sourceActive
          landsTail sourceAt contextAt eval processes saved tr s' step
    have dstAt : piece.commands.val[piece.cursor.val + 3]? = some dst := by simpa using at_ 3
    obtain ⟨values, read, outcome⟩ := exec_next_cases runtime folded s sourceAt step
    obtain ⟨context, contextAt, rfl⟩ := read_snapshot_one read
    rcases outcome with ⟨results, p, left, regs, eval, written⟩ | ⟨exc, p, left, eval⟩
    · obtain ⟨value, rfl⟩ := writes_one written
      obtain ⟨r, dstIs, slotIs, dstRange, aliasFree⟩ := dstPlaced dst d (.inl dstAt) dstOk
      have notSnapshot : d ≠ 2048 := by
        have := operand_register_below (dstIs ▸ dstOk)
        omega
      have typesFit : piece.state.val_types.val.length < 2 ^ 32 := by
        obtain ⟨typesNext, _, small⟩ := piece.command_kept stopAt within commandRun
        have := ((bs_match_command_grows commandRun).types.trans typesNext).length_le
        omega
      exact piece.tail_step projected unique fits stopAt within tagAt named dstAt typesFit empty sourceAt contextAt
        eval processes saved dstIs slotIs dstRange aliasFree notSnapshot
        (by rcases last with h | h
            · exact .inl h
            · right; simp [Frontend.bsCmdWidth] at h; omega) tr s' step
    · have typesFit : piece.state.val_types.val.length < 2 ^ 32 := by
        obtain ⟨typesNext, _, small⟩ := piece.command_kept stopAt within commandRun
        have := ((bs_match_command_grows commandRun).types.trans typesNext).length_le
        omega
      exact (piece.tail_fail projected unique fits stopAt within tagAt named dstAt typesFit empty sourceAt contextAt
        eval processes).continues saved tr s' step
  | get binary flagsArg sizeArg unit dst =>
    obtain ⟨nmEq, x', u, tail, rfl, rfl⟩ := args
    have flagsAt : piece.commands.val[piece.cursor.val + 2]? = some flagsArg := by simpa using at_ 2
    have sizeAt : piece.commands.val[piece.cursor.val + 3]? = some sizeArg := by simpa using at_ 3
    have unitAt : piece.commands.val[piece.cursor.val + 4]? = some (.Unsigned u) := by simpa using at_ 4
    have dstAt : piece.commands.val[piece.cursor.val + 5]? = some dst := by simpa using at_ 5
    have inRange := sizes sizeArg (.inr sizeAt)
    cases binary with
    | true =>
      subst nmEq
      by_cases empty : piece.state.hstack.val = []
      swap
      · obtain ⟨handler, outer, sourceActive⟩ := piece.source_handler empty (uncaught empty)
        obtain ⟨_, _, _, _, afterRead, afterExc, afterPrim, exc', _, _, readRun, excRun, primRun, writeRun, _,
          unitFits⟩ := binary_parts tagAt (by simpa using named) flagsAt sizeAt unitAt dstAt commandRun
        obtain ⟨raw, rfl⟩ := LiftExcEdge.exc_edge_some
          (by rw [(BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.2.2.1]; exact empty) excRun
        have lands : piece.EdgeLands program sizeArg handler := by
          intro v' st' readRun'
          rw [readRun] at readRun'
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective readRun')
          exact piece.edge_lands_from setting codeFits stopAt within sourceActive (uncaught empty) commandRun
            (read_grows readRun) (BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.1
            (BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.2.2.1 (read_labels readRun)
            ((BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.1.trans piece.active)
            (fun excRun' => by
              rw [excRun] at excRun'
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective excRun')
              exact prim1_write_grows primRun writeRun)
        obtain ⟨blocksFit, _, _⟩ := lands readRun excRun
        obtain ⟨_, litsExc, typesExc, _⟩ := LiftExcEdge.exc_edge_frame excRun blocksFit
        have castEq : (UScalar.cast .U32 u).val = u.val := by
          rw [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (by simpa using unitFits)
        have kept : ∀ {v' : ssa.ValId} {st' : FnLift},
            FnLift.read piece.state piece.site.lifted.input sizeArg piece.site.bytecode = ok (.Ok v', st') →
            st'.new_lits.val <+: piece.site.lifted.emitted.new_lits.val ∧ st'.val_types.val.length < 2 ^ 32 ∧
            ∀ (id : ssa.ValId) (ty : ssa.ValType), st'.val_types.val[id.val]? = some ty →
              piece.site.fn.val_types.val[id.val]? = some ty :=
          kept_of_next (piece.command_kept stopAt within commandRun) readRun
            ⟨typesExc.trans (prim1_kept primRun).1, (prim1_kept primRun).2.trans litsExc⟩
          (write_kept writeRun)
        obtain ⟨src, d, decoded, dstOk, loweredEq⟩ := Frontend.bsMatchPiece_binary lowerRun
        have sourceAt := fetched
        rw [image, loweredEq] at sourceAt
        simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
          LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords] at sourceAt
        obtain ⟨values, read, outcome⟩ := exec_next_cases runtime folded s sourceAt step
        obtain ⟨context, x, contextAt, sizeValue, rfl⟩ := read_snapshot_two read
        rcases outcome with ⟨results, p, left, regs, eval, written⟩ | ⟨exc, p, left, eval⟩
        · obtain ⟨value, rfl⟩ := writes_one written
          obtain ⟨r, dstIs, slotIs, dstRange, aliasFree⟩ := dstPlaced dst d (.inr dstAt) dstOk
          have notSnapshot : d ≠ 2048 := by
            have := operand_register_below (dstIs ▸ dstOk)
            omega
          rw [← castEq] at sourceAt eval
          exact piece.binary_caught_step projected unique fits stopAt within empty tagAt (by simpa using named) flagsAt
            sizeAt unitAt dstAt decoded sizeValue contextAt inRange linked kept lands sourceAt eval processes saved dstIs slotIs
            dstRange aliasFree notSnapshot
            (by rcases last with h | h
                · exact .inl h
                · right; simp [Frontend.bsCmdWidth] at h; omega) tr s' step
        · rw [← castEq] at sourceAt eval
          obtain ⟨litsKept, _, typesKept⟩ := kept readRun
          exact piece.read_prim_fail_caught projected unique fits
            (fun _ _ _ _ _ caught lowered => get_binary_caught_lowered caught lowered) readRun excRun primRun writeRun
            (piece.command_rows stopAt within commandRun) decoded sizeValue contextAt inRange linked litsKept typesKept
            sourceActive lands sourceAt eval processes saved tr s' step
      obtain ⟨_, _, _, _, afterRead, afterExc, afterPrim, exc', _, _, readRun, excRun, primRun, writeRun, _,
        unitFits⟩ := binary_parts tagAt (by simpa using named) flagsAt sizeAt unitAt dstAt commandRun
      obtain ⟨rfl, rfl⟩ := LiftLiteral.exc_edge_none
        (by rw [(BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.2.2.1]; exact empty) excRun
      have castEq : (UScalar.cast .U32 u).val = u.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by simpa using unitFits)
      have kept : ∀ {v' : ssa.ValId} {st' : FnLift},
          FnLift.read piece.state piece.site.lifted.input sizeArg piece.site.bytecode = ok (.Ok v', st') →
          st'.new_lits.val <+: piece.site.lifted.emitted.new_lits.val ∧ st'.val_types.val.length < 2 ^ 32 ∧
          ∀ (id : ssa.ValId) (ty : ssa.ValType), st'.val_types.val[id.val]? = some ty →
            piece.site.fn.val_types.val[id.val]? = some ty :=
        kept_of_next (piece.command_kept stopAt within commandRun) readRun (prim1_kept primRun)
        (write_kept writeRun)
      obtain ⟨src, d, decoded, dstOk, loweredEq⟩ := Frontend.bsMatchPiece_binary lowerRun
      have sourceAt := fetched
      rw [image, loweredEq] at sourceAt
      simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
        LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords] at sourceAt
      obtain ⟨values, read, outcome⟩ := exec_next_cases runtime folded s sourceAt step
      obtain ⟨context, x, contextAt, sizeValue, rfl⟩ := read_snapshot_two read
      rcases outcome with ⟨results, p, left, regs, eval, written⟩ | ⟨exc, p, left, eval⟩
      · obtain ⟨value, rfl⟩ := writes_one written
        obtain ⟨r, dstIs, slotIs, dstRange, aliasFree⟩ := dstPlaced dst d (.inr dstAt) dstOk
        have notSnapshot : d ≠ 2048 := by
          have := operand_register_below (dstIs ▸ dstOk)
          omega
        rw [← castEq] at sourceAt eval
        exact piece.binary_step projected unique fits stopAt within empty tagAt (by simpa using named) flagsAt sizeAt
          unitAt dstAt decoded sizeValue contextAt inRange linked kept sourceAt eval processes saved dstIs slotIs
          dstRange aliasFree notSnapshot
          (by rcases last with h | h
              · exact .inl h
              · right; simp [Frontend.bsCmdWidth] at h; omega) tr s' step
      · rw [← castEq] at sourceAt eval
        obtain ⟨litsKept, valuesFit, typesKept⟩ := kept readRun
        exact (piece.read_prim_fail projected unique fits empty (fun _ _ _ lowered => get_binary_lowered lowered)
          readRun primRun writeRun (piece.command_rows stopAt within commandRun) decoded sizeValue contextAt inRange
          linked litsKept typesKept valuesFit sourceAt eval processes).continues saved tr s' step
    | false =>
      subst nmEq
      by_cases empty : piece.state.hstack.val = []
      swap
      · obtain ⟨handler, outer, sourceActive⟩ := piece.source_handler empty (uncaught empty)
        obtain ⟨flagsW, sizeFlagW, _, _, afterRead, afterExc, afterPrim, exc', flagsRunW, sizeFlagRunW, readRun, excRun,
          primRun, writeRun, _, unitFits⟩ := integer_parts tagAt (by simpa using named) flagsAt sizeAt unitAt dstAt commandRun
        obtain ⟨raw, rfl⟩ := LiftExcEdge.exc_edge_some
          (by rw [(BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.2.2.1]; exact empty) excRun
        have lands : piece.EdgeLands program sizeArg handler := by
          intro v' st' readRun'
          rw [readRun] at readRun'
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective readRun')
          exact piece.edge_lands_from setting codeFits stopAt within sourceActive (uncaught empty) commandRun
            (read_grows readRun) (BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.1
            (BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.2.2.1 (read_labels readRun)
            ((BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.1.trans piece.active)
            (fun excRun' => by
              rw [excRun] at excRun'
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective excRun')
              exact prim1_write_grows primRun writeRun)
        obtain ⟨blocksFit, _, _⟩ := lands readRun excRun
        obtain ⟨_, litsExc, typesExc, _⟩ := LiftExcEdge.exc_edge_frame excRun blocksFit
        have castEq : (UScalar.cast .U32 u).val = u.val := by
          rw [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (by simpa using unitFits)
        have kept : ∀ {v' : ssa.ValId} {st' : FnLift},
            FnLift.read piece.state piece.site.lifted.input sizeArg piece.site.bytecode = ok (.Ok v', st') →
            st'.new_lits.val <+: piece.site.lifted.emitted.new_lits.val ∧ st'.val_types.val.length < 2 ^ 32 ∧
            ∀ (id : ssa.ValId) (ty : ssa.ValType), st'.val_types.val[id.val]? = some ty →
              piece.site.fn.val_types.val[id.val]? = some ty :=
          kept_of_next (piece.command_kept stopAt within commandRun) readRun
            ⟨typesExc.trans (prim1_kept primRun).1, (prim1_kept primRun).2.trans litsExc⟩
          (write_kept writeRun)
        obtain ⟨endian, signed, src, d, flagsOk, decoded, dstOk, loweredEq⟩ := Frontend.bsMatchPiece_integer lowerRun
        have sourceAt := fetched
        rw [image, loweredEq] at sourceAt
        simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
          LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords] at sourceAt
        obtain ⟨values, read, outcome⟩ := exec_next_cases runtime folded s sourceAt step
        obtain ⟨context, x, contextAt, sizeValue, rfl⟩ := read_snapshot_two read
        rcases outcome with ⟨results, p, left, regs, eval, written⟩ | ⟨exc, p, left, eval⟩
        · obtain ⟨value, rfl⟩ := writes_one written
          obtain ⟨r, dstIs, slotIs, dstRange, aliasFree⟩ := dstPlaced dst d (.inr dstAt) dstOk
          have notSnapshot : d ≠ 2048 := by
            have := operand_register_below (dstIs ▸ dstOk)
            omega
          exact piece.integer_caught_step projected unique fits stopAt within empty tagAt (by simpa using named) flagsAt
            sizeAt unitAt dstAt decoded sizeValue contextAt inRange linked kept lands
            (fun flags sizeFlag flagsRun sizeFlagRun => by
              have both : CoreToFullSsa.flagEndian (flags ||| sizeFlag) = endian ∧
                  (flags ||| sizeFlag).val.testBit 2 = signed := by
                by_cases literal : ∃ i, flagsArg = .LiteralRef i
                · exact literalFlags flagsArg sizeArg endian signed flags sizeFlag literal flagsOk flagsRun sizeFlagRun
                · exact integer_flags_agree (fun i h => literal ⟨i, h⟩) flagsOk flagsRun sizeFlagRun
              obtain ⟨endianEq, signedEq⟩ := both
              rw [castEq, endianEq, signedEq]
              exact ⟨sourceAt, eval⟩)
            processes saved dstIs slotIs dstRange aliasFree notSnapshot
            (by rcases last with h | h
                · exact .inl h
                · right; simp [Frontend.bsCmdWidth] at h; omega) tr s' step
        · have both : CoreToFullSsa.flagEndian (flagsW ||| sizeFlagW) = endian ∧
              (flagsW ||| sizeFlagW).val.testBit 2 = signed := by
            by_cases literal : ∃ i, flagsArg = .LiteralRef i
            · exact literalFlags flagsArg sizeArg endian signed flagsW sizeFlagW literal flagsOk flagsRunW sizeFlagRunW
            · exact integer_flags_agree (fun i h => literal ⟨i, h⟩) flagsOk flagsRunW sizeFlagRunW
          obtain ⟨endianEq, signedEq⟩ := both
          rw [← castEq, ← endianEq, ← signedEq] at sourceAt eval
          obtain ⟨litsKept, _, typesKept⟩ := kept readRun
          exact piece.read_prim_fail_caught projected unique fits
            (fun _ _ _ _ _ caught lowered => get_integer_caught_lowered caught lowered) readRun excRun primRun writeRun
            (piece.command_rows stopAt within commandRun) decoded sizeValue contextAt inRange linked litsKept typesKept
            sourceActive lands sourceAt eval processes saved tr s' step
      obtain ⟨flagsW, sizeFlagW, _, _, afterRead, afterExc, afterPrim, exc', flagsRunW, sizeFlagRunW, readRun, excRun,
        primRun, writeRun, _, unitFits⟩ := integer_parts tagAt (by simpa using named) flagsAt sizeAt unitAt dstAt commandRun
      obtain ⟨rfl, rfl⟩ := LiftLiteral.exc_edge_none
        (by rw [(BeamcProofs.Top.LiftReadPrefix.read_mono readRun piece.active).fields.2.2.2.2.1]; exact empty) excRun
      have castEq : (UScalar.cast .U32 u).val = u.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by simpa using unitFits)
      have kept : ∀ {v' : ssa.ValId} {st' : FnLift},
          FnLift.read piece.state piece.site.lifted.input sizeArg piece.site.bytecode = ok (.Ok v', st') →
          st'.new_lits.val <+: piece.site.lifted.emitted.new_lits.val ∧ st'.val_types.val.length < 2 ^ 32 ∧
          ∀ (id : ssa.ValId) (ty : ssa.ValType), st'.val_types.val[id.val]? = some ty →
            piece.site.fn.val_types.val[id.val]? = some ty :=
        kept_of_next (piece.command_kept stopAt within commandRun) readRun (prim1_kept primRun)
        (write_kept writeRun)
      obtain ⟨endian, signed, src, d, flagsOk, decoded, dstOk, loweredEq⟩ := Frontend.bsMatchPiece_integer lowerRun
      have sourceAt := fetched
      rw [image, loweredEq] at sourceAt
      simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
        LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords] at sourceAt
      obtain ⟨values, read, outcome⟩ := exec_next_cases runtime folded s sourceAt step
      obtain ⟨context, x, contextAt, sizeValue, rfl⟩ := read_snapshot_two read
      rcases outcome with ⟨results, p, left, regs, eval, written⟩ | ⟨exc, p, left, eval⟩
      · obtain ⟨value, rfl⟩ := writes_one written
        obtain ⟨r, dstIs, slotIs, dstRange, aliasFree⟩ := dstPlaced dst d (.inr dstAt) dstOk
        have notSnapshot : d ≠ 2048 := by
          have := operand_register_below (dstIs ▸ dstOk)
          omega
        exact piece.integer_step projected unique fits stopAt within empty tagAt (by simpa using named) flagsAt sizeAt
          unitAt dstAt decoded sizeValue contextAt inRange linked kept
          (fun flags sizeFlag flagsRun sizeFlagRun => by
            have both : CoreToFullSsa.flagEndian (flags ||| sizeFlag) = endian ∧
                (flags ||| sizeFlag).val.testBit 2 = signed := by
              by_cases literal : ∃ i, flagsArg = .LiteralRef i
              · exact literalFlags flagsArg sizeArg endian signed flags sizeFlag literal flagsOk flagsRun sizeFlagRun
              · exact integer_flags_agree (fun i h => literal ⟨i, h⟩) flagsOk flagsRun sizeFlagRun
            obtain ⟨endianEq, signedEq⟩ := both
            rw [castEq, endianEq, signedEq]
            exact ⟨sourceAt, eval⟩)
          processes saved dstIs slotIs dstRange aliasFree notSnapshot
          (by rcases last with h | h
              · exact .inl h
              · right; simp [Frontend.bsCmdWidth] at h; omega) tr s' step
      · have both : CoreToFullSsa.flagEndian (flagsW ||| sizeFlagW) = endian ∧
            (flagsW ||| sizeFlagW).val.testBit 2 = signed := by
          by_cases literal : ∃ i, flagsArg = .LiteralRef i
          · exact literalFlags flagsArg sizeArg endian signed flagsW sizeFlagW literal flagsOk flagsRunW sizeFlagRunW
          · exact integer_flags_agree (fun i h => literal ⟨i, h⟩) flagsOk flagsRunW sizeFlagRunW
        obtain ⟨endianEq, signedEq⟩ := both
        rw [← castEq, ← endianEq, ← signedEq] at sourceAt eval
        obtain ⟨litsKept, valuesFit, typesKept⟩ := kept readRun
        exact (piece.read_prim_fail projected unique fits empty (fun _ _ _ lowered => get_integer_lowered lowered)
          readRun primRun writeRun (piece.command_rows stopAt within commandRun) decoded sizeValue contextAt inRange
          linked litsKept typesKept valuesFit sourceAt eval processes).continues saved tr s' step

theorem mapM_some_length {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs' ih =>
    cases ha : f a with
    | none => simp [List.mapM_cons, ha] at h
    | some b =>
      cases hxs : xs'.mapM f with
      | none => simp [List.mapM_cons, ha, hxs] at h
      | some bs =>
        simp only [List.mapM_cons, ha, hxs, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        subst h; simp [ih hxs]

open BeamcProofs.Top.LiftHopGeneric in
/-- **The last command ends the instruction.** The instruction's source width is the snapshot and
one piece per decoded command (`InBlockWidth`); when the command under the cursor reaches the end
of the list, no command decodes after it, so the next bytecode starts one past the piece. -/
theorem MatchPiecePlacement.last_pc (inBlock : InBlockWidth)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {program : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real program folded)
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame) :
    ∀ (i : U32) (nm : String), piece.commands.val[piece.cursor.val]? = some (.Atom i) →
      piece.site.lifted.input.m.atoms.val[i.val]? = some nm →
      piece.site.context.offsets[piece.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∨
        piece.cursor.val + 1 + Frontend.bsCmdWidth nm < piece.commands.val.length := by
  intro i nm tagAt named
  by_cases more : piece.cursor.val + 1 + Frontend.bsCmdWidth nm < piece.commands.val.length
  · exact .inr more
  left
  obtain ⟨ins, pieces, insAt, lowerRun, width⟩ :=
    inBlock runtime core real program folded ⟨piece.sourceStart, s.stack, s.process⟩
      ⟨piece.targetStart, t.stack, t.process⟩ setting piece.site
  rw [piece.fetched] at insAt
  obtain rfl := Option.some.inj insAt
  have op : piece.instruction.opcode.val = 182 := by rw [piece.opcode]; rfl
  obtain ⟨lowered, lowering, rfl⟩ := LiftGuard.lowerSource_bsMatch op lowerRun
  obtain ⟨failArg', contextArg', list, fail, src, cmds, rest, args, failed, _, decoded, piecesRun, rfl⟩ :=
    Frontend.lowerInstruction_bsMatch op lowering
  rw [piece.arguments] at args
  simp only [List.cons.injEq, and_true] at args
  obtain ⟨rfl, _, commandsEq⟩ := args
  have listed := piece.commandList
  rw [commandsEq] at listed
  have sameList : piece.commands.val = list.val := by
    rw [← Result.ok_injective listed]
    exact BeamcProofs.Ssa.deref_val _
  rw [piece.site.sameModule, ← sameList] at decoded
  have aligned := piece.emitted.aligned (cmds := cmds) (by simpa using decoded)
  have restLength := mapM_some_length piecesRun
  have dropped : piece.commands.val.drop piece.cursor.val = .Atom i :: piece.commands.val.drop (piece.cursor.val + 1) := by
    have inside : piece.cursor.val < piece.commands.val.length := piece.pending
    rw [List.drop_eq_getElem_cons inside]
    congr
    simpa [List.getElem?_eq_getElem inside] using tagAt
  cases tailEq : cmds.drop piece.done with
  | nil =>
    rw [tailEq] at aligned
    have empty := Frontend.bsMatchCommands_eq_nil aligned
    simp only [List.drop_eq_nil_iff] at empty
    have := piece.pending
    omega
  | cons c cs =>
    rw [tailEq, dropped] at aligned
    obtain ⟨i', nm', restArgs, headEq, named', _, _, restDec, _⟩ := Frontend.bsMatchCommands_cons aligned
    simp only [List.cons.injEq, beam.BeamArg.Atom.injEq] at headEq
    obtain ⟨rfl, rfl⟩ := headEq
    have nmEq : nm' = nm := Option.some.inj (named'.symm.trans named)
    rw [nmEq] at restDec
    have noMore : (piece.commands.val.drop (piece.cursor.val + 1)).drop (Frontend.bsCmdWidth nm) = [] := by
      simp only [List.drop_drop, List.drop_eq_nil_iff]
      omega
    rw [noMore, Frontend.bsMatchCommands_nil] at restDec
    obtain rfl := (Option.some.inj restDec).symm
    have count : cmds.length = piece.done + 1 := by
      have := congrArg List.length tailEq
      simp only [List.length_drop, List.length_cons, List.length_nil] at this
      omega
    rw [width, piece.sourcePoint]
    simp only [List.length_map, List.length_cons, restLength, count, Option.some.injEq]
    omega

open BeamcProofs.Top.LiftHopGeneric in
/-- **The instruction is inside its block** (`PlacementInsideAll` at the instruction's start, whose
source piece is the snapshot `move`, not a `jump`). -/
theorem MatchPiecePlacement.inside (piecesDecode : PlacementPieces) (insideAll : PlacementInsideAll)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {program : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real program folded)
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame) :
    ∃ stop, piece.site.state.bend.val[piece.site.block.val]? = some stop ∧ piece.site.bytecode < stop := by
  obtain ⟨ins, pieces, insAt, lowerRun, _, image⟩ :=
    piecesDecode runtime core real program folded ⟨piece.sourceStart, s.stack, s.process⟩
      ⟨piece.targetStart, t.stack, t.process⟩ setting piece.site
  rw [piece.fetched] at insAt
  obtain rfl := Option.some.inj insAt
  have op : piece.instruction.opcode.val = 182 := by rw [piece.opcode]; rfl
  obtain ⟨lowered, lowering, rfl⟩ := LiftGuard.lowerSource_bsMatch op lowerRun
  obtain ⟨_, _, _, _, src, _, rest, _, _, _, _, _, rfl⟩ := Frontend.lowerInstruction_bsMatch op lowering
  obtain ⟨instruction, fetched, imaged⟩ := image 0 (.reference (.exec .move [src] [2048])) (by simp)
  have moveEq := BeamcProofs.Top.LiftF0Sites.image_move imaged
  simp only [Nat.add_zero] at fetched
  exact insideAll runtime core real program folded ⟨piece.sourceStart, s.stack, s.process⟩
    ⟨piece.targetStart, t.stack, t.process⟩ instruction setting piece.site fetched
    (by rw [moveEq]; simp [instrFamily, primFamily])

open private MatchCommand MatchCommand.ensure MatchCommand.get MatchCommand.skip MatchCommand.tail
  MatchCommand.equal lowerMatchCommand from BeamcProofs.Frontend.DecodeInstructions in
/-- Every `bs_match` command lowers to a primitive (`FullBeam.Instr.exec`). -/
theorem bsMatchPiece_exec {ctx : Frontend.Context} {fail : Option Nat} {c : Frontend.BsMatchCommand}
    {lowered : FullBeam.Instr} (run : Frontend.bsMatchPiece ctx fail c = some lowered) :
    ∃ op args dsts fail', lowered = .exec op args dsts fail' := by
  unfold Frontend.bsMatchPiece at run
  cases c <;> simp only [lowerMatchCommand, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at run
  all_goals first
    | (obtain rfl := run; exact ⟨_, _, _, _, rfl⟩)
    | (obtain ⟨_, _, _, _, rfl⟩ := run; exact ⟨_, _, _, _, rfl⟩)
    | (obtain ⟨_, _, _, _, _, _, rfl⟩ := run; exact ⟨_, _, _, _, rfl⟩)
    | (obtain ⟨_, _, rfl⟩ := run; exact ⟨_, _, _, _, rfl⟩)

open BeamcProofs.Top.LiftHopGeneric in
/-- The source image of a primitive is a primitive or a missing closure: neither a lowered label
(`jump`) nor a handler landing (`try_case` / `catch_end`). -/
theorem image_exec_not_head {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {point : Point} {op : Prim}
    {args : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
    {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference (.exec op args dsts fail)) instruction) :
    (∀ pc, instruction ≠ .reference (.jump pc)) ∧
      ∀ slot, instruction ≠ .reference (.tryCase slot) ∧ instruction ≠ .reference (.catchEnd slot) := by
  have resolved : ∃ op', LiftSourceNames.resolveRecords real.records (.reference (.exec op args dsts fail)) =
      .reference (.exec op' args dsts fail) := by
    unfold LiftSourceNames.resolveRecords
    split
    · rename_i same
      simp only [LiftGuard.SourceInstruction.reference.injEq, FullBeam.Instr.exec.injEq] at same
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same
      exact ⟨_, rfl⟩
    · exact ⟨op, rfl⟩
  obtain ⟨op', resolvedEq⟩ := resolved
  have shape : (∃ op'', instruction = .reference (.exec op'' args dsts fail)) ∨
      instruction = .missingClosure := by
    rw [image, resolvedEq]
    simp only [LiftSourceNames.canonicalInstruction]
    cases canonicalEq : LiftSourceNames.canonicalPrimitive real.names op' with
    | none => exact .inr (by simp [LiftIndirect.foldInstruction])
    | some mapped => exact .inl ⟨mapped, by simp [LiftIndirect.foldInstruction]⟩
  refine ⟨fun pc same => ?_, fun slot => ⟨fun same => ?_, fun same => ?_⟩⟩ <;>
    rcases shape with ⟨_, rfl⟩ | rfl <;> cases same

open BeamcProofs.Top.LiftHopGeneric in
/-- **Nothing is caught at a `bs_match` piece** of a state that keeps `CAUGHT-AT-HEAD`
(`LiftCaughtAtHead.CaughtInv`): the folded source there is the image of a lowered command, a
primitive (`LiftCaughtAtHead.uncaught_of_fetch`). Discharges the `uncaught` premise of `command_step`
in `continuing`. -/
theorem MatchPiecePlacement.uncaught_of_inv (piecesDecode : PlacementPieces)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {program : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real program folded)
    {s t : State World} (piece : MatchPiecePlacement core s.frame t.frame)
    (caughtInv : LiftCaughtAtHead.CaughtInv folded s) : s.frame.caught = none := by
  obtain ⟨_, _, _, lowered, instruction, _, _, lowerRun, fetched, image⟩ :=
    piece.source_command piecesDecode setting
  obtain ⟨op, args, dsts, fail', rfl⟩ := bsMatchPiece_exec lowerRun
  obtain ⟨notJump, notLanding⟩ := image_exec_not_head image
  exact LiftCaughtAtHead.uncaught_of_fetch caughtInv fetched notJump notLanding

open BeamcProofs.Top.LiftHopGeneric in
open private bitsFlags from BeamcProofs.Frontend.DecodeInstructions in
/-- **A literal flag list at a frame placement** (`BSM-LITERAL-FLAGS`): the word the lifter's `bs_flags`
reads from a literal list, at any of its states, has the source decoder's byte order and signedness. The
lifter reads the list from its pool, which holds the plan's prepared literals and is a prefix of the
program's pool (`LinkedLift.pool`), with the atom names the linkage names, so
`LiftBinaryFlags.bs_flags_literal` applies. -/
theorem FramePlacement.literal_flag_word
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {program : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real program folded)
    {s t : Frame} (site : FramePlacement core s t)
    (literals : ∀ (i : Nat) (id : U32) (v : FullVal), site.lifted.input.mc.lit_map.val[i]? = some id →
      site.context.literals[i]? = some (some v) →
      (CoreToFullSsa.programLink (funIndex := none) core).literal id.val = some v)
    {st : FnLift} {index : Usize} {i : U32} {endian : Endian} {signed : Bool} {flags : U32}
    (decoded : bitsFlags site.context (.LiteralRef i) = some (endian, signed))
    (flagsRun : FnLift.bs_flags st site.lifted.input (.LiteralRef i) index = ok (.Ok flags)) :
    CoreToFullSsa.flagEndian flags = endian ∧ flags.val.testBit 2 = signed := by
  obtain ⟨plan, prepared, atoms, -, begun, inCore⟩ := site.lifted.pool _ setting.prog
  have samePlan : plan = real.plan := by
    have h := prepared.symm.trans real.prepares
    have e := Result.ok_injective h
    injection e
  subst samePlan
  obtain ⟨plan', info, prepared', -, -, atCtx, -⟩ := site.lifted.origin _ setting.prog
  have samePlan' : plan' = real.plan := by
    have h := prepared'.symm.trans real.prepares
    have e := Result.ok_injective h
    injection e
  subst samePlan'
  obtain ⟨j, -, ctxOf⟩ := site.contextOrigin _ setting.prog
  obtain ⟨contextLink, -⟩ := BeamcProofs.Top.LiftAtomSite.moduleContext_fields ctxOf
  obtain ⟨planT, preparedT, _, _, atomTable, _⟩ := LiftProgram.lift_program_tables real.lifts
  have samePlanT : planT = real.plan := by
    rw [real.prepares] at preparedT
    have e := Result.ok_injective preparedT
    injection e with e
    exact e.symm
  subst samePlanT
  have names : site.context.link.names = site.lifted.input.atoms.val := by
    rw [contextLink, atoms, BeamcProofs.Ssa.deref_val]
    show real.link.names = _
    rw [real.linkNames, atomTable]
  have preparedWith : BeamcCore.Lift.ssa.program.lift_prepare_with_on_load real.beam false =
      ok (.Ok real.plan) := by
    have h := real.prepares
    unfold BeamcCore.Lift.ssa.program.lift_prepare at h
    exact h
  have rootInside : ∀ root, FnLift.lit_root st site.lifted.input i = ok root →
      root.val < site.lifted.input.lits.val.length := fun root run =>
    Nat.lt_of_lt_of_le (LiftProgram.prepared_lit_root preparedWith (List.mem_of_getElem? atCtx) run)
      begun.length_le
  exact LiftBinaryFlags.bs_flags_literal names
    (fun _ _ found => LiftLiteralArena.prefix_getElem? inCore found) rootInside
    (fun id v mapped resolved => literals i.val id v mapped resolved) decoded flagsRun

open BeamcProofs.Top.LiftHopGeneric in
open private bitsFlags from BeamcProofs.Frontend.DecodeInstructions in
/-- **A literal flag list at a `bs_match` piece** (`BSM-LITERAL-FLAGS`): an `integer` command whose
flags are a literal list (`LiteralRef`) gets the source decoder's byte order and signedness
(`FramePlacement.literal_flag_word`); the size flag leaves both bits (`size_flag_none`). -/
theorem MatchPiecePlacement.literal_flags
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {program : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real program folded)
    {s t : Frame} (piece : MatchPiecePlacement core s t)
    (literals : ∀ (i : Nat) (id : U32) (v : FullVal), piece.site.lifted.input.mc.lit_map.val[i]? = some id →
      piece.site.context.literals[i]? = some (some v) →
      (CoreToFullSsa.programLink (funIndex := none) core).literal id.val = some v) :
    ∀ (flagsArg sizeArg : beam.BeamArg) (endian : Endian) (signed : Bool) (flags sizeFlag : U32),
      (∃ i, flagsArg = .LiteralRef i) →
      bitsFlags piece.site.context flagsArg = some (endian, signed) →
      FnLift.bs_flags piece.state piece.site.lifted.input flagsArg piece.site.bytecode = ok (.Ok flags) →
      FnLift.bs_default_size_flag piece.state piece.site.lifted.input sizeArg none piece.site.bytecode =
        ok (.Ok sizeFlag) →
      CoreToFullSsa.flagEndian (flags ||| sizeFlag) = endian ∧ (flags ||| sizeFlag).val.testBit 2 = signed := by
  rintro flagsArg sizeArg endian signed flags sizeFlag ⟨i, rfl⟩ decoded flagsRun sizeRun
  obtain ⟨endianW, signedW⟩ := piece.site.literal_flag_word setting literals decoded flagsRun
  have size : sizeFlag.val = 0 ∨ sizeFlag.val = 256 := .inl (by rw [size_flag_none sizeRun]; rfl)
  rw [LiftBinaryEvalAgree.flagEndian_eq] at endianW ⊢
  rw [or_size_low size (by omega : 1 < 8), or_size_low size (by omega : 4 < 8),
    or_size_low size (by omega : 2 < 8)]
  exact ⟨endianW, signedW⟩

open BeamcProofs.Top.LiftHopGeneric BeamcProofs.Top.LiftReadPrefix in
open private MatchCommand MatchCommand.ensure MatchCommand.get MatchCommand.skip MatchCommand.tail
  MatchCommand.equal from BeamcProofs.Frontend.DecodeInstructions in
open private bitsFlags from BeamcProofs.Frontend.DecodeInstructions in
/-- **A `bs_match` piece is a continuing site** (`ContinuingSite.piece`). The shared G4 inputs give
the placement facts (`PlacementPieces`, `InBlockWidth`, `PlacementInsideAll`, `UniqueIds`, `PlacementFits`,
`RegistersBelow`, `PlacementEntered`, `F0CodeFits`), the placed function's immediates are linked (`linked`),
and the command list names no typed register (`untyped`, `BSM-DST-PLAIN`; the certified build's
`check_narrow` gives it by `NarrowRegisters.bsMatchUntyped_of_registers`), so the destinations are plain
registers. The premise is that clause only, not `check_narrow` itself, whose opcode allow list refuses 182
today and would make this theorem vacuous. A literal flag list is read through the program's literal link (`literal_flags`,
`BSM-LITERAL-FLAGS`). The remaining premises are `M1-X-NARROW`, the state invariant
`CAUGHT-AT-HEAD` (`caughtInv`, which every state of a source run keeps,
`LiftCaughtAtHead.segment_inv`; it gives nothing caught at the piece, `uncaught_of_inv`). A caught
`get_tail` needs no premise on the projection: its row has a handler edge, and a reference program
has none (`LiftSsaExt.reference_no_handler`, F-B #1632), so the program is the extended one. -/
theorem MatchPiecePlacement.continuing (piecesDecode : PlacementPieces) (inBlock : InBlockWidth)
    (insideAll : PlacementInsideAll) (uniqueIds : UniqueIds) (placementFits : PlacementFits)
    (registersAll : BeamcProofs.Top.LiftHopGeneric.RegistersBelow)
    (enteredAll : BeamcProofs.Top.LiftHopGeneric.PlacementEntered)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {program : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real program folded) (codeFits : BeamcProofs.Top.LiftHopGeneric.F0CodeFits real)
    {s t : State World} (agree : StatesAgree core program s t) (piece : MatchPiecePlacement core s.frame t.frame)
    (xNarrow : piece.site.state.lay.nx.val ≤ 1024)
    (linked : ImmediatesLinked core piece.site.context piece.site.lifted.input piece.site.lifted.emitted)
    (untyped : ∀ items : alloc.vec.Vec beam.BeamArg, .List items ∈ piece.instruction.args.val →
      ∀ b ∈ items.val, ∀ r isY ty, b ≠ .TypedReg r isY ty)
    (caughtInv : LiftCaughtAtHead.CaughtInv folded s)
    :
    ContinuingSite runtime folded program core s t none := by
  have uncaught : piece.state.hstack.val ≠ [] → s.frame.caught = none :=
    fun _ => piece.uncaught_of_inv piecesDecode setting caughtInv
  obtain ⟨stop, stopAt, within⟩ := piece.inside piecesDecode insideAll setting
  have dstPlain : ∀ (dstArg : beam.BeamArg) (r : U32) (isY : Bool) (ty : U32),
      (piece.commands.val[piece.cursor.val + 3]? = some dstArg ∨
        piece.commands.val[piece.cursor.val + 5]? = some dstArg) → dstArg ≠ .TypedReg r isY ty := by
    intro dstArg r isY ty at_
    obtain ⟨items, argIs, itemsIs⟩ := list_of_items piece.commandList
      (List.ne_nil_of_length_pos (by have := piece.pending; omega))
    have mem : dstArg ∈ items.val := by
      rw [← itemsIs]
      exact at_.elim List.mem_of_getElem? List.mem_of_getElem?
    exact untyped items (by simp [piece.arguments, argIs]) dstArg mem r isY ty
  have literalFlags := piece.literal_flags setting linked.literals
  exact .piece (.matchPiece piece) (piece.command_step piecesDecode setting (uniqueIds core real)
    (placementFits runtime core real program folded _ _ setting piece.site) stopAt within
    (piece.fail_lands setting codeFits enteredAll stopAt within) (piece.last_pc inBlock setting) linked
    registersAll xNarrow dstPlain literalFlags codeFits uncaught agree.saved agree.process)

end BeamcProofs.Sim.BeamToSsa.LiftMixed
