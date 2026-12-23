import BeamcProofs.Top.LiftDataSites

/-! # Moves and term data, by opcode (G4 `arith`)

`OpcodeSites .arith` for `move` (64), `init` (17), `swap` (169), `get_list` (65), `get_tuple_element` (66),
`put_list` (69), `get_hd` / `get_tl` (162 / 163) and `put_tuple2` (164), for any operand the front end accepts.
-/

namespace BeamcProofs.Top.LiftDataOpcodes

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftFrame (Register RegistersAgree RegistersSized)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftDataSites
open BeamcProofs.Top.LiftRecordFamilySites (arg_at)
open BeamcProofs.Top.LiftReadPrefix (RegistersBelow)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

open private lowerSingle from BeamcProofs.Frontend.DecodeInstructions

set_option maxHeartbeats 2000000

/-! ## The front end -/

/-- An instruction other than `loop_rec_end` (24) and `bs_match` (182) lowers to one reference instruction. -/
theorem single_lowered {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (not24 : ins.opcode.val ≠ 24) (not182 : ins.opcode.val ≠ 182)
    (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ i, lowerSingle ctx pc ins.opcode.val ins.args.val = some i ∧ l = [i] := by
  have single : Frontend.lowerInstruction ctx pc ins =
      (lowerSingle ctx pc ins.opcode.val ins.args.val).map fun i => [i] := by
    unfold Frontend.lowerInstruction
    split
    · rename_i is _; exact absurd is not24
    · rename_i is _; exact absurd is not182
    · rfl
  rw [single] at low
  obtain ⟨i, at_, rfl⟩ := Option.map_eq_some_iff.mp low
  exact ⟨i, at_, rfl⟩

/-- `move` (64). -/
theorem move_decoded {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (at_ : lowerSingle ctx pc 64 args = some i) :
    ∃ a b src d, args = [a, b] ∧ ctx.src a = some src ∧ Frontend.register b = some d ∧
      i = .exec .move [src] [d] := by
  match args, at_ with
  | [a, b], at_ =>
    obtain ⟨src, ha, at_⟩ := Option.bind_eq_some_iff.mp (show (ctx.src a).bind (fun src =>
      (Frontend.register b).bind fun d => some (FullBeam.Instr.exec .move [src] [d])) = some i from at_)
    obtain ⟨d, hb, at_⟩ := Option.bind_eq_some_iff.mp at_
    exact ⟨a, b, src, d, rfl, ha, hb, (Option.some.inj at_).symm⟩
  | [], at_ => cases at_
  | [_], at_ => cases at_
  | _ :: _ :: _ :: _, at_ => cases at_

/-- `init` (17). -/
theorem init_decoded {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (at_ : lowerSingle ctx pc 17 args = some i) :
    ∃ b d, args = [b] ∧ Frontend.register b = some d ∧ i = .exec .move [.lit .nil] [d] := by
  match args, at_ with
  | [b], at_ =>
    obtain ⟨d, hb, at_⟩ := Option.bind_eq_some_iff.mp (show (Frontend.register b).bind (fun d =>
      some (FullBeam.Instr.exec .move [.lit .nil] [d])) = some i from at_)
    exact ⟨b, d, rfl, hb, (Option.some.inj at_).symm⟩
  | [], at_ => cases at_
  | _ :: _ :: _, at_ => cases at_

/-- `get_tuple_element` (66). -/
theorem tuple_get_decoded {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (at_ : lowerSingle ctx pc 66 args = some i) :
    ∃ a index b src d, args = [a, .Unsigned index, b] ∧ ctx.src a = some src ∧ Frontend.register b = some d ∧
      i = .exec (.tupleGet index.val) [src] [d] := by
  match args, at_ with
  | [a, u, b], at_ =>
    cases u with
    | Unsigned index =>
      obtain ⟨src, ha, at_⟩ := Option.bind_eq_some_iff.mp (show (ctx.src a).bind (fun src =>
        (Frontend.register b).bind fun d => some (FullBeam.Instr.exec (.tupleGet index.val) [src] [d])) =
          some i from at_)
      obtain ⟨d, hb, at_⟩ := Option.bind_eq_some_iff.mp at_
      exact ⟨a, index, b, src, d, rfl, ha, hb, (Option.some.inj at_).symm⟩
    | _ => cases at_
  | [], at_ => cases at_
  | [_], at_ => cases at_
  | [_, u], at_ => cases u <;> cases at_
  | _ :: u :: _ :: _ :: _, at_ => cases u <;> cases at_

/-- `get_hd` (162) and `get_tl` (163). -/
theorem cons_get_decoded {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (head : Bool) (at_ : lowerSingle ctx pc (if head then 162 else 163) args = some i) :
    ∃ a b src d, args = [a, b] ∧ ctx.src a = some src ∧ Frontend.register b = some d ∧
      i = .exec (if head then .consHead else .consTail) [src] [d] := by
  match args, at_ with
  | [a, b], at_ =>
    obtain ⟨src, ha, at_⟩ := Option.bind_eq_some_iff.mp (show (ctx.src a).bind (fun src =>
      (Frontend.register b).bind fun d =>
        some (FullBeam.Instr.exec (if head then .consHead else .consTail) [src] [d])) = some i by
          cases head <;> exact at_)
    obtain ⟨d, hb, at_⟩ := Option.bind_eq_some_iff.mp at_
    exact ⟨a, b, src, d, rfl, ha, hb, (Option.some.inj at_).symm⟩
  | [], at_ => cases head <;> cases at_
  | [_], at_ => cases head <;> cases at_
  | _ :: _ :: _ :: _, at_ => cases head <;> cases at_

/-- `put_tuple2` (164). -/
theorem make_tuple_decoded {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (at_ : lowerSingle ctx pc 164 args = some i) :
    ∃ b items srcs d, args = [b, .List items] ∧ items.val.mapM ctx.src = some srcs ∧
      Frontend.register b = some d ∧ i = .exec .makeTuple srcs [d] := by
  match args, at_ with
  | [b, l], at_ =>
    cases l with
    | List items =>
      obtain ⟨srcs, hs, at_⟩ := Option.bind_eq_some_iff.mp (show (items.val.mapM ctx.src).bind (fun srcs =>
        (Frontend.register b).bind fun d => some (FullBeam.Instr.exec .makeTuple srcs [d])) = some i from at_)
      obtain ⟨d, hb, at_⟩ := Option.bind_eq_some_iff.mp at_
      exact ⟨b, items, srcs, d, rfl, hs, hb, (Option.some.inj at_).symm⟩
    | _ => cases at_
  | [], at_ => cases at_
  | [_], at_ => cases at_
  | _ :: l :: _ :: _, at_ => cases l <;> cases at_

/-- `put_list` (69). -/
theorem make_cons_decoded {ctx : Frontend.Context} {ins : beam.BeamInstr} {data : LiftGuard.SourceData}
    (op : ins.opcode.val = 69) (decoded : LiftGuard.decodeData ctx ins = some data) :
    ∃ a b c sa sb d, ins.args.val = [a, b, c] ∧ ctx.src a = some sa ∧ ctx.src b = some sb ∧
      Frontend.register c = some d ∧ data = ⟨.makeCons, [sa, sb], [d]⟩ := by
  unfold LiftGuard.decodeData at decoded
  split at decoded
  · rename_i a b c _ args
    obtain ⟨sa, ha, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨sb, hb, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨d, hc, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    exact ⟨a, b, c, sa, sb, d, args, ha, hb, hc, (Option.some.inj decoded).symm⟩
  all_goals first | omega | cases decoded

/-- `get_list` (65). -/
theorem split_cons_decoded {ctx : Frontend.Context} {ins : beam.BeamInstr} {data : LiftGuard.SourceData}
    (op : ins.opcode.val = 65) (decoded : LiftGuard.decodeData ctx ins = some data) :
    ∃ a b c src h l, ins.args.val = [a, b, c] ∧ ctx.src a = some src ∧ Frontend.register b = some h ∧
      Frontend.register c = some l ∧ data = ⟨.splitCons, [src], [h, l]⟩ := by
  unfold LiftGuard.decodeData at decoded
  split at decoded
  case h_2 a b c _ args =>
    obtain ⟨src, ha, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨h, hb, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨l, hc, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    exact ⟨a, b, c, src, h, l, args, ha, hb, hc, (Option.some.inj decoded).symm⟩
  all_goals first | omega | cases decoded

/-- `swap` (169). -/
theorem swap_decoded {ctx : Frontend.Context} {ins : beam.BeamInstr} {data : LiftGuard.SourceData}
    (op : ins.opcode.val = 169) (decoded : LiftGuard.decodeData ctx ins = some data) :
    ∃ a b x y, ins.args.val = [a, b] ∧ Frontend.register a = some x ∧ Frontend.register b = some y ∧
      data = ⟨.swap, [.reg x, .reg y], [x, y]⟩ := by
  unfold LiftGuard.decodeData at decoded
  split at decoded
  case h_3 a b _ args =>
    obtain ⟨x, ha, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨y, hb, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    exact ⟨a, b, x, y, args, ha, hb, (Option.some.inj decoded).symm⟩
  all_goals first | omega | cases decoded

/-! ## What a placed instruction gives -/

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

/-- A placed `arith` instruction whose opcode is neither a type guard, a data instruction, `loop_rec_end` nor
`bs_match` is one reference instruction. -/
theorem placed_reference (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    (family : instrFamily instruction = .arith)
    (other : op ∉ [24, 182, 48, 52, 56, 57, 58, 65, 69, 169]) :
    ∃ i, instruction = .reference i ∧ p.rest = [] ∧
      lowerSingle p.site.context s.frame.point.pc op p.ins.args.val = some i := by
  have opcode := p.opcode
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
  rcases arith_lowered p.lowered family with ⟨f, l, same, low, restEq, _⟩ | ⟨_, _, decoded, _⟩ | ⟨_, _, decoded, _⟩
  · obtain ⟨i, at_, shape⟩ := single_lowered (by omega) (by omega) low
    obtain ⟨rfl, rfl⟩ := List.cons.inj shape
    exact ⟨f, same, restEq, by rw [opcode] at at_; exact at_⟩
  · have := guard_opcode decoded
    omega
  · have := data_opcode decoded
    omega

/-- A placed data instruction. -/
theorem placed_data (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    (family : instrFamily instruction = .arith) (data : op = 65 ∨ op = 69 ∨ op = 169) :
    ∃ d, instruction = .data d ∧ p.rest = [] ∧ LiftGuard.decodeData p.site.context p.ins = some d := by
  have opcode := p.opcode
  rcases arith_lowered p.lowered family with ⟨_, _, _, _, _, inside⟩ | ⟨_, _, decoded, _⟩ | ⟨d, same, decoded, rest⟩
  · exfalso
    rw [opcode] at inside
    rcases data with rfl | rfl | rfl <;> revert inside <;> decide
  · exfalso
    have := guard_opcode decoded
    omega
  · exact ⟨d, same, rest, decoded⟩

/-- The dispatch of a placed instruction. -/
theorem placed_dispatch (p : PlacedAt runtime core real lifted folded entry s t op instruction) :
    ∃ skip after, FnLift.lift_instr p.site.state p.site.lifted.input p.site.bytecode p.site.block =
      ok (.Ok skip, after) :=
  p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within

/-- The opcode as the lifter's `U16`. -/
theorem opcode_is (p : PlacedAt runtime core real lifted folded entry s t op instruction) {o : U16}
    (value : o.val = op) : p.ins.opcode = o := UScalar.eq_of_val_eq (p.opcode.trans value.symm)

/-! ## The opcodes -/

/-- **`move`** (64). -/
theorem move_opcode : OpcodeSites .arith 64 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨i, same, single, at_⟩ := placed_reference p family (by decide)
  obtain ⟨a, b, src, d, args, srcDec, dstDec, rfl⟩ := move_decoded at_
  obtain ⟨skip, after, dispatch⟩ := placed_dispatch p
  obtain ⟨rfl, a', b', id, readState, aAt, bAt, read, write⟩ :=
    LiftF0Sites.move_parts p.found (opcode_is p rfl) dispatch
  obtain rfl : a' = a := Result.ok_injective (aAt.symm.trans
    (by simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, args]))
  obtain rfl : b' = b := Result.ok_injective (bAt.symm.trans
    (by simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, args]))
  obtain ⟨x, value⟩ := LiftRecordFamilySites.read_one (p.fetched.trans (congrArg some same))
    (LiftExecOutcome.ne_stuck_of_next moves)
  exact ⟨none, .placed p.site (bind_site p single dispatch (LiftReadPrefix.read_mono read p.site.active) write dstDec
    (by rw [args]; simp) same value (one_operand p read (p.inRange (by rw [args]; simp)) srcDec value))⟩

/-- **`init`** (17): a move of `nil`. -/
theorem init_opcode : OpcodeSites .arith 17 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨i, same, single, at_⟩ := placed_reference p family (by decide)
  obtain ⟨b, d, args, dstDec, rfl⟩ := init_decoded at_
  obtain ⟨skip, after, dispatch⟩ := placed_dispatch p
  obtain ⟨b', id, readState, bAt, read, write, rfl⟩ := init_run p.found (opcode_is p rfl) dispatch
  obtain rfl := Result.ok_injective (bAt.symm.trans (arg_at (k := 0#usize) (x := b) (by simp [args])))
  exact ⟨none, .placed p.site (bind_site p single dispatch (LiftReadPrefix.read_mono read p.site.active) write dstDec
    (by rw [args]; simp) same (value := .nil) rfl (one_operand p (src := .lit .nil) read trivial rfl rfl))⟩

/-- The decoder refuses a tuple index above `u32::MAX`. -/
theorem decoded_index {core : ssa.SsaProgram} (real : RealLift core) {m : beam.BeamModule}
    (member : m ∈ real.beam.modules.val) {ins : beam.BeamInstr} (inCode : ins ∈ m.code.val)
    (op : ins.opcode.val = 66) (index : U64) (found : ins.args.val[1]? = some (.Unsigned index)) :
    index.val < 2 ^ 32 := by
  obtain ⟨decoded, dv, checked⟩ := DecoderFacts.decoded_checked real member inCode
  have opcode : ins.opcode = 66#u16 := UScalar.eq_of_val_eq (by simpa using op)
  have small := DecoderFacts.checked_fits (p := 1#usize) (q := beamc_core.beam.validate.NO_POSITION)
    (DecoderFacts.checked_narrowed checked) (by rw [opcode]; with_unfolding_all rfl) found
  rw [U32.max_eq] at small
  omega

/-- **`get_tuple_element`** (66). -/
theorem tuple_get_opcode : OpcodeSites .arith 66 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨i, same, single, at_⟩ := placed_reference p family (by decide)
  obtain ⟨a, index, b, src, d, args, srcDec, dstDec, rfl⟩ := tuple_get_decoded at_
  have small := decoded_index real p.inModule p.inCode p.opcode index (by rw [args]; rfl)
  obtain ⟨skip, after, dispatch⟩ := placed_dispatch p
  obtain ⟨a', field, b', readState, value, id, allocated, emitted, offset, aAt, fieldAt, bAt, offsetAt, read, fresh,
    emit, write, rfl⟩ := LiftLiteral.tuple_projection_parts p.found (opcode_is p rfl) dispatch
  obtain rfl := Result.ok_injective (aAt.symm.trans (arg_at (k := 0#usize) (x := a) (by simp [args])))
  obtain rfl := Result.ok_injective (fieldAt.symm.trans (arg_at (k := 1#usize) (x := .Unsigned index)
    (by simp [args])))
  obtain rfl := Result.ok_injective (bAt.symm.trans (arg_at (k := 2#usize) (x := b) (by simp [args])))
  obtain rfl : index = offset := Result.ok_injective offsetAt
  have fieldIs := LiftB0Tuples.cast_index small
  obtain ⟨fields, v, tuple, selected⟩ := LiftB0Tuples.tupleGet_ran (p.fetched.trans (congrArg some same)) moves
  exact ⟨none, .placed p.site (one_row_site p single (srcs := [src])
    (data := .tupleElement value (UScalar.cast .U32 index) id)
    (opcode_is p rfl) dispatch (LiftReadPrefix.read_mono read p.site.active) fresh rfl emit write rfl dstDec
    (by rw [args]; simp) (by rw [same]; simp only [LiftData.Instruction.source, fieldIs])
    (.tupleElement (by rw [fieldIs]; exact selected)) (by simp [tuple])
    (one_operand p read (p.inRange (by rw [args]; simp)) srcDec tuple) trivial)⟩

/-- **`get_hd`** (162) and **`get_tl`** (163). -/
theorem cons_get_opcode (head : Bool) : OpcodeSites .arith (if head then 162 else 163) := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨i, same, single, at_⟩ := placed_reference p family (by cases head <;> decide)
  obtain ⟨a, b, src, d, args, srcDec, dstDec, rfl⟩ := cons_get_decoded head at_
  obtain ⟨skip, after, dispatch⟩ := placed_dispatch p
  have opcode : p.ins.opcode = if head then 162#u16 else 163#u16 := opcode_is p (by cases head <;> rfl)
  obtain ⟨a', b', readState, value, id, allocated, emitted, aAt, bAt, read, fresh, emit, write, rfl⟩ :=
    LiftLiteral.cons_projection_parts p.found opcode dispatch
  obtain rfl := Result.ok_injective (aAt.symm.trans (arg_at (k := 0#usize) (x := a) (by simp [args])))
  obtain rfl := Result.ok_injective (bAt.symm.trans (arg_at (k := 1#usize) (x := b) (by simp [args])))
  obtain ⟨first, rest, cons⟩ := LiftB0Tuples.consElement_ran (p.fetched.trans (congrArg some same)) moves
  exact ⟨none, .placed p.site (one_row_site p single (data := .consElement head value id) opcode dispatch
    (LiftReadPrefix.read_mono read p.site.active) fresh rfl emit write rfl dstDec (by rw [args]; simp) same
    (.consElement head first rest) (by simp [cons])
    (one_operand p read (p.inRange (by rw [args]; simp)) srcDec cons) trivial)⟩

/-- **`put_list`** (69). -/
theorem make_cons_opcode : OpcodeSites .arith 69 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨data, same, single, decoded⟩ := placed_data p family (by decide)
  obtain ⟨a, b, c, sa, sb, d, args, aDec, bDec, dstDec, rfl⟩ := make_cons_decoded p.opcode decoded
  obtain ⟨skip, after, dispatch⟩ := placed_dispatch p
  obtain ⟨a', b', c', first, second, headId, tailId, id, allocated, emitted, aAt, bAt, cAt, readA, readB, fresh, emit,
    write, rfl⟩ := LiftLiteral.cons_lift_parts p.found (opcode_is p rfl) dispatch
  obtain rfl := Result.ok_injective (aAt.symm.trans (arg_at (k := 0#usize) (x := a) (by simp [args])))
  obtain rfl := Result.ok_injective (bAt.symm.trans (arg_at (k := 1#usize) (x := b) (by simp [args])))
  obtain rfl := Result.ok_injective (cAt.symm.trans (arg_at (k := 2#usize) (x := c) (by simp [args])))
  obtain ⟨⟨x, xRead⟩, ⟨y, yRead⟩⟩ := LiftB0Tuples.makeCons_ran (p.fetched.trans (congrArg some same)) moves
  have mono := LiftReadPrefix.read_mono readA p.site.active
  exact ⟨none, .placed p.site (one_row_site p single (data := .cons headId tailId id) (opcode_is p rfl) dispatch
    (mono.trans (LiftReadPrefix.read_mono readB (mono.fields.2.2.1.trans p.site.active))) fresh rfl emit write rfl
    dstDec (by rw [args]; simp) same (.cons x y) (by simp [xRead, yRead])
    (two_operands p readA readB (p.inRange (by rw [args]; simp)) (p.inRange (by rw [args]; simp)) aDec bDec xRead
      yRead) trivial)⟩

/-- **`put_tuple2`** (164). -/
theorem make_tuple_opcode : OpcodeSites .arith 164 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨i, same, single, at_⟩ := placed_reference p family (by decide)
  obtain ⟨b, items, srcs, d, args, srcsDec, dstDec, rfl⟩ := make_tuple_decoded at_
  obtain ⟨skip, after, dispatch⟩ := placed_dispatch p
  obtain ⟨list, b', elems, vs, readState, id, allocated, row, emitted, listAt, bAt, elemsAt, read, fresh, made, emit,
    write, rfl⟩ := LiftLiteral.tuple_lift_parts p.found (opcode_is p rfl) dispatch
  obtain rfl := Result.ok_injective (listAt.symm.trans (arg_at (k := 1#usize) (x := .List items) (by simp [args])))
  obtain rfl := Result.ok_injective (bAt.symm.trans (arg_at (k := 0#usize) (x := b) (by simp [args])))
  rw [LiftB0Tuple.list_of_list] at elemsAt
  obtain rfl := Result.ok_injective elemsAt
  obtain rfl : row = .MakeTuple id vs false := by
    unfold ssa.lift.make_tuple_instr at made
    exact (Result.ok_injective made).symm
  have mono : LiftReadPrefix.Mono p.site.current p.site.state readState := by
    have loop := read
    simp only [FnLift.read_list] at loop
    exact LiftReadPrefix.read_list_loop_mono _ _ _ _ _ _ _ _ _ _ p.site.active loop
  obtain ⟨xs, values⟩ := LiftB0Tuple.exec_reads (p.fetched.trans (congrArg some same)) moves
  have items_below : ∀ a ∈ items.val, LiftReadPrefix.ArgInRange p.site.state a := fun a member =>
    LiftRecordFamilySites.argInRange_of_item (p.below (.List items) (by rw [args]; simp) a member)
  exact ⟨none, .placed p.site (one_row_site p single (data := .tuple vs id) (opcode_is p rfl) dispatch mono fresh rfl
    emit write rfl dstDec (by rw [args]; simp) same (.tuple xs) values
    (operand_list p read items_below srcsDec values) trivial)⟩

/-- **`swap`** (169): no row, each register is bound to the other's id. -/
theorem swap_opcode : OpcodeSites .arith 169 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨data, same, single, decoded⟩ := placed_data p family (by decide)
  obtain ⟨a, b, da, db, args, aDec, bDec, rfl⟩ := swap_decoded p.opcode decoded
  obtain ⟨skip, after, dispatch⟩ := placed_dispatch p
  obtain ⟨a', b', x, y, first, second, middle, aAt, bAt, readA, readB, writeA, writeB, rfl⟩ :=
    swap_run p.found (opcode_is p rfl) dispatch
  obtain rfl := Result.ok_injective (aAt.symm.trans (arg_at (k := 0#usize) (x := a) (by simp [args])))
  obtain rfl := Result.ok_injective (bAt.symm.trans (arg_at (k := 1#usize) (x := b) (by simp [args])))
  have aIn : a' ∈ p.ins.args.val := by rw [args]; simp
  have bIn : b' ∈ p.ins.args.val := by rw [args]; simp
  have aSrc : p.site.context.src a' = some (.reg da) := by
    simp [Frontend.Context.src, Frontend.source, aDec]
  have bSrc : p.site.context.src b' = some (.reg db) := by
    simp [Frontend.Context.src, Frontend.source, bDec]
  obtain ⟨ra, namesA, rfl, rangeA, freeA⟩ := destination p aDec aIn
  obtain ⟨rb, namesB, rfl, rangeB, freeB⟩ := destination p bDec bIn
  have fetched := p.fetched.trans (congrArg some same)
  obtain ⟨⟨va, aRead⟩, ⟨vb, bRead⟩⟩ : (∃ v, s.frame.regs ra.beamSlot = some v) ∧
      ∃ v, s.frame.regs rb.beamSlot = some v := by
    have ran := moves
    rw [LiftGuard.source_fetch_data runtime folded s fetched] at ran
    simp only [LiftGuard.SourceData.step, List.mapM_cons, List.mapM_nil, FullBeam.Src.read] at ran
    cases ha : s.frame.regs ra.beamSlot with
    | none => simp [ha] at ran
    | some va =>
      cases hb : s.frame.regs rb.beamSlot with
      | none => simp [ha, hb] at ran
      | some vb => exact ⟨⟨va, rfl⟩, ⟨vb, rfl⟩⟩
  have mono1 := LiftReadPrefix.read_mono readA p.site.active
  have mono := mono1.trans (LiftReadPrefix.read_mono readB (mono1.fields.2.2.1.trans p.site.active))
  have layR := mono.fields.2.1
  have sizedR : RegistersSized second := sized_of_same p.site.registerWidth layR mono.fields.1
  have rangeA' := inRange_of_lay layR rangeA
  obtain ⟨shapeA, writtenA, sizedM⟩ := write_named namesA rangeA' sizedR writeA
  have layM : middle.lay = second.lay := by rw [shapeA]
  have rangeB' := inRange_of_lay layM (inRange_of_lay layR rangeB)
  obtain ⟨shapeB, writtenB, sizedB⟩ := write_named namesB rangeB' sizedM writeB
  refine ⟨none, .placed p.site (data_site p single (data := .swap x y) (opcode_is p rfl) dispatch mono rfl rfl
    (.done _) (.next writeA (.next writeB (.done _))) (by rw [shapeB, shapeA]) (by rw [shapeB, shapeA])
    (by rw [shapeB, shapeA]) sizedB same (.swap va vb) (by simp [FullBeam.Src.read, aRead, bRead]) rfl
    (two_operands p readA readB (p.inRange aIn) (p.inRange bIn) aSrc bSrc aRead bRead) (fun _ => trivial) ?_)⟩
  intro regs below agree operands
  obtain ⟨heldX, heldY⟩ : regs (CoreToFullSsa.slot p.site.entry.params.val x) = some va ∧
      regs (CoreToFullSsa.slot p.site.entry.params.val y) = some vb := by
    simp only [LiftData.Instruction.inputs, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil,
      CoreToFullSsa.operand, FullSsa.Operand.read] at operands
    cases hx : regs (CoreToFullSsa.slot p.site.entry.params.val x) with
    | none => simp [hx] at operands
    | some vx =>
      cases hy : regs (CoreToFullSsa.slot p.site.entry.params.val y) with
      | none => simp [hx, hy] at operands
      | some vy => simpa [hx, hy] using operands
  exact registers_write_bound rangeB' (unaliased_of_lay layM (unaliased_of_lay layR freeB)) (by rw [shapeB]) writtenB
    sizedM heldX (registers_write_bound rangeA' (unaliased_of_lay layR freeA) layM writtenA sizedR heldY agree)

/-- **`get_list`** (65): two rows, the head's destination is written first. -/
theorem split_cons_opcode : OpcodeSites .arith 65 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨data, same, single, decoded⟩ := placed_data p family (by decide)
  obtain ⟨a, b, c, src, dh, dl, args, srcDec, hDec, lDec, rfl⟩ := split_cons_decoded p.opcode decoded
  obtain ⟨skip, after, dispatch⟩ := placed_dispatch p
  obtain ⟨a', b', c', readState, value, h, l, hAlloc, lAlloc, hEmit, lEmit, hWrite, aAt, bAt, cAt, read, freshH,
    freshL, emitH, emitL, writeH, writeL, rfl⟩ := LiftLiteral.get_list_parts p.found (opcode_is p rfl) dispatch
  obtain rfl := Result.ok_injective (aAt.symm.trans (arg_at (k := 0#usize) (x := a) (by simp [args])))
  obtain rfl := Result.ok_injective (bAt.symm.trans (arg_at (k := 1#usize) (x := b) (by simp [args])))
  obtain rfl := Result.ok_injective (cAt.symm.trans (arg_at (k := 2#usize) (x := c) (by simp [args])))
  obtain ⟨rh, namesH, rfl, rangeH, freeH⟩ := destination p hDec (by rw [args]; simp)
  obtain ⟨rl, namesL, rfl, rangeL, freeL⟩ := destination p lDec (by rw [args]; simp)
  obtain ⟨first, rest, cons⟩ := LiftB0Tuples.splitCons_ran (p.fetched.trans (congrArg some same)) moves
  have kept := dispatch_kept p.site.lifted p.site.emission p.site.active p.stopAt p.within dispatch
  have mono := LiftReadPrefix.read_mono read p.site.active
  have layR := mono.fields.2.1
  have sizedR : RegistersSized readState := sized_of_same p.site.registerWidth layR mono.fields.1
  have shapeHA := LiftRegisters.value_allocation_shape freshH
  have shapeLA := LiftRegisters.value_allocation_shape freshL
  have shapeHE := (LiftLiteral.emit_fields emitH).1
  have shapeLE := (LiftLiteral.emit_fields emitL).1
  have layE : lEmit.lay = readState.lay := by rw [shapeLE, shapeHE, shapeLA, shapeHA]
  have regsE : lEmit.regs = readState.regs := by rw [shapeLE, shapeHE, shapeLA, shapeHA]
  have rangeH' := inRange_of_lay layR rangeH
  obtain ⟨shapeH, writtenH, sizedH⟩ := write_named namesH (inRange_of_lay layE rangeH')
    (sized_of_same sizedR layE regsE) writeH
  have layH : hWrite.lay = readState.lay := by rw [shapeH]; exact layE
  have rangeL' := inRange_of_lay layH (inRange_of_lay layR rangeL)
  obtain ⟨shapeL, writtenL, sizedL⟩ := write_named namesL rangeL' sizedH writeL
  have typesH := LiftB0Tuple.new_val_types freshH
  have typesL := LiftB0Tuple.new_val_types freshL
  have typesA : after.val_types.val = lAlloc.val_types.val := by rw [shapeL, shapeH, shapeLE, shapeHE]
  have fitL : lAlloc.val_types.val.length < 2 ^ 32 := by rw [← typesA]; exact p.site.lifted.values_fit kept.1
  have lenH := congrArg List.length typesH
  have lenL := congrArg List.length typesL
  simp only [List.length_append, List.length_singleton] at lenH lenL
  have hIs := (LiftReadPrefix.new_val_shape freshH (by omega)).2.2
  have lIs := (LiftReadPrefix.new_val_shape freshL (by omega)).2.2
  refine ⟨none, .placed p.site (data_site p single (data := .splitCons value h l) (opcode_is p rfl) dispatch mono
    (by rw [shapeLA, shapeHA]) (by rw [shapeLA, shapeHA]) (.next emitH (.next emitL (.done _)))
    (.next writeH (.next writeL (.done _)))
    (by rw [typesA, typesL, typesH, List.append_assoc]; exact List.prefix_append _ _)
    (by rw [shapeL, shapeH, shapeLE, shapeHE, shapeLA, shapeHA])
    (by rw [shapeL, shapeH, shapeLE, shapeHE, shapeLA, shapeHA]) sizedL same (.splitCons first rest)
    (by simp [cons]) rfl (one_operand p read (p.inRange (by rw [args]; simp)) srcDec cons) ?_ ?_)⟩
  · intro named equal
    have ids : h.val = value.val :=
      congrArg (fun x : ssa.ValId => x.val) (CoreToFullSsa.slot_injective _ equal)
    omega
  intro regs below agree _
  have agreeH : RegistersAgree hWrite p.site.entry.params.val (s.frame.regs.write rh.beamSlot first)
      (regs.write (CoreToFullSsa.slot p.site.entry.params.val h) first) :=
    LiftPrimDispatchSites.registers_write_fresh rangeH' (unaliased_of_lay layR freeH) layH
      (by rw [writtenH, regsE, liftSlot_of_lay layE]) sizedR below (le_of_eq hIs.symm) agree
  -- the head's id is allocated when the tail's register is written
  let mid : FnLift := { hWrite with val_types := hAlloc.val_types }
  have midBelow : RegistersBelow mid :=
    LiftPrimDispatchSites.registers_below_write below (slot := rh.liftSlot readState) (id := h)
      (by show hWrite.regs.val = _; rw [writtenH, regsE, liftSlot_of_lay layE])
      (by show _ ≤ hAlloc.val_types.val.length; omega) (by show h.val < hAlloc.val_types.val.length; omega)
  exact LiftPrimDispatchSites.registers_write_fresh (state := mid) (dst := rl) (id := l) (value := rest)
    (inRange_of_lay (show mid.lay = hWrite.lay from rfl) rangeL')
    (unaliased_of_lay (show mid.lay = readState.lay from layH) (unaliased_of_lay layR freeL))
    (by show after.lay = hWrite.lay; rw [shapeL])
    (by show after.regs.val = hWrite.regs.val.set _ _; rw [writtenL]; rfl) sizedH midBelow
    (by show hAlloc.val_types.val.length ≤ l.val; omega) (agreeH.transport (b := mid) rfl rfl)

end BeamcProofs.Top.LiftDataOpcodes
