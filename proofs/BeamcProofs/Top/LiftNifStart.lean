import BeamcProofs.Top.LiftReadPrefix
import BeamcProofs.Top.LiftHopF0Fallthrough
import BeamcProofs.Top.LiftFreshRow
import BeamcProofs.Top.LiftHopReads
import BeamcProofs.Sim.BeamToSsa.LiftExcEdgeLanding
import BeamcProofs.Abi
import Batteries.Tactic.OpenPrivate

/-! # `nif_start` at a placement (NIFSTART-PLACED (b))

The dispatch of a `-nifs` stub's `nif_start` (179) with no handler open and an arity the
register file holds (`lift_nif_start`): three constant rows (`M`, `F`, `A`) and the query
`Prim [loaded] NifStart [M, F, A] none` on the open row, two fresh rows `nif` and `cont`, the open
row closed by `Branch loaded nif [] cont []`, `nif` closed by `TailCallApply M F x_args`, the cursor
on `cont`. -/

namespace BeamcProofs.Top.LiftNifStart

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Sim.BeamToSsa
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- A small arity is a small integer (`small_fits`). -/
theorem small_fits_arity {v : I64} (small : 0 ≤ v.val ∧ v.val < 256) : ssa.program.small_fits v = ok true := by
  unfold ssa.program.small_fits
  have spec := BeamcProofs.Abi.encode_small_spec v
  rw [if_pos (by unfold BeamcProofs.Abi.smallMin BeamcProofs.Abi.smallMax; omega)] at spec
  obtain ⟨t, encoded, -⟩ := spec
  rw [encoded]
  simp only [bind_ok]
  rfl

/-- `emit_constant` on the open row: one `Term` value, the constant row appended, the row set in
place (`LiftReadPrefix.emit_constant_shape` with the block list). -/
theorem emit_constant_set {state after : FnLift} {constant : ssa.lift.TermConstant} {id : ssa.ValId}
    {current : U32} {row : ssa.SsaBlock}
    (run : FnLift.emit_constant state constant = ok (id, after))
    (fits : state.val_types.val.length < 2 ^ 32)
    (active : state.cur = some current) (rowAt : state.blocks.val[current.val]? = some row) :
    ∃ instruction instrs, ssa.lift.constant_instr id constant = ok instruction ∧
      after = { state with val_types := after.val_types, blocks := after.blocks } ∧
      after.val_types.val = state.val_types.val ++ [.Term] ∧ id.val = state.val_types.val.length ∧
      after.blocks.val = state.blocks.val.set current.val { row with instrs } ∧
      instrs.val = row.instrs.val ++ [instruction] := by
  unfold FnLift.emit_constant at run
  obtain ⟨⟨dst, allocated⟩, fresh, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨instruction, made, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨emitted, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨allocatedEq, types, number⟩ := LiftReadPrefix.new_val_shape fresh fits
  obtain ⟨emittedEq, blocks⟩ := LiftLiteral.emit_fields emitRun
  have activeAllocated : allocated.cur = some current := by rw [allocatedEq]; exact active
  rw [activeAllocated] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  have sameBlocks : allocated.blocks = state.blocks := by rw [allocatedEq]
  rw [sameBlocks, rowAt] at found
  obtain rfl := Option.some.inj found
  refine ⟨instruction, instrs, made, ?_, ?_, number, ?_, appended⟩
  · rw [emittedEq, allocatedEq]
  · rw [emittedEq]; exact types
  · rw [updated, sameBlocks]

/-- `emit` on the open row appends the row in place. -/
theorem emit_set {state after : FnLift} {instruction : ssa.SsaInstr} {current : U32} {row : ssa.SsaBlock}
    (run : FnLift.emit state instruction = ok after)
    (active : state.cur = some current) (rowAt : state.blocks.val[current.val]? = some row) :
    ∃ instrs, after = { state with blocks := after.blocks } ∧
      after.blocks.val = state.blocks.val.set current.val { row with instrs } ∧
      instrs.val = row.instrs.val ++ [instruction] := by
  obtain ⟨emittedEq, blocks⟩ := LiftLiteral.emit_fields run
  rw [active] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  rw [rowAt] at found
  obtain rfl := Option.some.inj found
  exact ⟨instrs, emittedEq, updated, appended⟩

/-- `terminate` closes the open row in place. -/
theorem terminate_set {state out : FnLift} {term : ssa.SsaTerm} {current : U32} {row : ssa.SsaBlock}
    (run : FnLift.terminate state term = ok out) (active : state.cur = some current)
    (rowAt : state.blocks.val[current.val]? = some row) :
    out = { state with blocks := out.blocks, cur := none } ∧
      out.blocks.val = state.blocks.val.set current.val { row with term } := by
  unfold FnLift.terminate at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨rows, closed⟩, step, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  rw [active] at step
  have inside : current.val < state.blocks.slice.val.length := (List.getElem?_eq_some_iff.mp rowAt).1
  obtain ⟨rows', spec, shape⟩ :=
    BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec state.blocks.slice current term inside
  rw [spec] at step
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
  have rowEq : state.blocks.slice.val[current.val] = row :=
    Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans rowAt)
  refine ⟨rfl, ?_⟩
  show rows'.val = _
  rw [shape, rowEq]
  rfl

/-- **The dispatch of `nif_start`** on an open row with no handler and an arity below 256. -/
theorem lift_nif_start_query {state after : FnLift} {input : LiftInput} {idx : Usize}
    {current : U32} {row : ssa.SsaBlock}
    (run : FnLift.lift_nif_start state input idx = ok (.Ok (), after))
    (narrow : state.fi.arity.val < 256) (noHandler : state.hstack.val = [])
    (active : state.cur = some current) (rowAt : state.blocks.val[current.val]? = some row)
    (valsFit : state.val_types.val.length + 4 < 2 ^ 32) (rowsFit : state.blocks.val.length + 2 < 2 ^ 32) :
    ∃ (ids : alloc.vec.Vec ssa.ValId) (mv fv av loaded : ssa.ValId) (arity : I64)
      (dsts args : alloc.vec.Vec ssa.ValId) (nif cont : U32) (instrs : alloc.vec.Vec ssa.SsaInstr),
      FnLift.x_args state input state.fi.arity idx = ok (.Ok ids) ∧
      arity.val = state.fi.arity.val ∧
      mv.val = state.val_types.val.length ∧ fv.val = mv.val + 1 ∧ av.val = mv.val + 2 ∧
      loaded.val = mv.val + 3 ∧ dsts.val = [loaded] ∧ args.val = [mv, fv, av] ∧
      instrs.val = row.instrs.val ++ [.ConstAtom mv input.mc.mod_atom, .ConstAtom fv state.fi.fun_atom,
        .ConstSmall av arity, .Prim dsts .NifStart args none] ∧
      nif.val = state.blocks.val.length ∧ cont.val = state.blocks.val.length + 1 ∧
      after = { state with val_types := after.val_types, blocks := after.blocks, cur := some cont } ∧
      after.val_types.val = state.val_types.val ++ [.Term, .Term, .Term, .Bool] ∧
      after.blocks.val = (state.blocks.val.set current.val
        { row with instrs, term := .Branch loaded nif (alloc.vec.Vec.new _) cont (alloc.vec.Vec.new _) }) ++
        [{ LiftExcEdge.newRow nif with term := .TailCallApply mv fv ids }, LiftExcEdge.newRow cont] := by
  have inside : current.val < state.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAt).1
  unfold FnLift.lift_nif_start at run
  obtain ⟨i, iRun, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift] at iRun
  obtain rfl := (Result.ok_injective iRun).symm
  rw [if_neg (by
    unfold abi.CTX_X_MAX_ARGS
    intro big
    have := big
    simp only [ge_iff_le, UScalar.le_equiv, UScalar.cast_val_eq] at this
    scalar_tac)] at run
  obtain ⟨empty, emptyRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have emptyTrue : empty = true := by
    unfold alloc.vec.Vec.is_empty at emptyRun
    have := Result.ok_injective emptyRun
    rw [← this]; simp [noHandler]
  subst emptyTrue
  simp only [↓reduceIte] at run
  obtain ⟨r, xRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok ids =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
  obtain rfl := Result.ok_injective cfRun
  dsimp only at run
  -- M
  obtain ⟨⟨mv, s1⟩, mRun, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.const_atom_g at mRun
  obtain ⟨c1, is1, made1, e1, types1, mvEq, blocks1, instrs1⟩ :=
    emit_constant_set mRun (by omega) active rowAt
  simp only [ssa.lift.constant_instr] at made1
  obtain rfl := (Result.ok_injective made1).symm
  obtain ⟨v1, b1, e1'⟩ : ∃ v b, s1 = { state with val_types := v, blocks := b } := ⟨_, _, e1⟩
  subst e1'
  dsimp only at types1 blocks1
  have row1At : b1.val[current.val]? = some { row with instrs := is1 } := by
    rw [blocks1, List.getElem?_set_self inside]
  -- F
  obtain ⟨⟨fv, s2⟩, fRun, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.const_atom_g at fRun
  obtain ⟨c2, is2, made2, e2, types2, fvEq, blocks2, instrs2⟩ :=
    emit_constant_set fRun (by simp only [types1, List.length_append, List.length_singleton]; omega) active row1At
  simp only [ssa.lift.constant_instr] at made2
  obtain rfl := (Result.ok_injective made2).symm
  obtain ⟨v2, b2, e2'⟩ : ∃ v b, s2 = { state with val_types := v, blocks := b } := ⟨_, _, e2⟩
  subst e2'
  dsimp only at types2 blocks2 fvEq
  have inside1 : current.val < b1.val.length := by rw [blocks1, List.length_set]; exact inside
  have row2At : b2.val[current.val]? = some { row with instrs := is2 } := by
    rw [blocks2, List.getElem?_set_self inside1]
  -- A
  obtain ⟨arity, arityRun, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift] at arityRun
  obtain rfl := (Result.ok_injective arityRun).symm
  have arityVal : (UScalar.hcast .I64 state.fi.arity).val = state.fi.arity.val := by
    rw [UScalar.hcast_val_eq]
    apply Int.bmod_eq_of_le
    all_goals first | (simp [IScalarTy.numBits]; done) | (simp [IScalarTy.numBits]; omega)
  obtain ⟨⟨av, s3⟩, aRun, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.const_small at aRun
  rw [small_fits_arity (by rw [arityVal]; omega), bind_ok, if_pos rfl] at aRun
  obtain ⟨c3, is3, made3, e3, types3, avEq, blocks3, instrs3⟩ :=
    emit_constant_set aRun (by simp only [types2, types1, List.length_append, List.length_singleton]; omega)
      active row2At
  simp only [ssa.lift.constant_instr] at made3
  obtain rfl := (Result.ok_injective made3).symm
  obtain ⟨v3, b3, e3'⟩ : ∃ v b, s3 = { state with val_types := v, blocks := b } := ⟨_, _, e3⟩
  subst e3'
  dsimp only at types3 blocks3 avEq
  have inside2 : current.val < b2.val.length := by rw [blocks2, List.length_set]; exact inside1
  have row3At : b3.val[current.val]? = some { row with instrs := is3 } := by
    rw [blocks3, List.getElem?_set_self inside2]
  -- loaded
  obtain ⟨⟨loaded, s4⟩, vRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e4, types4, loadedEq⟩ := LiftReadPrefix.new_val_shape vRun
    (by simp only [types3, types2, types1, List.length_append, List.length_singleton]; omega)
  obtain ⟨v4, e4'⟩ : ∃ v, s4 = { state with val_types := v, blocks := b3 } := ⟨_, e4⟩
  subst e4'
  dsimp only at types4 loadedEq
  obtain ⟨y, yRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨y1, y1Run, run⟩ := (bind_eq_ok _ _ _).mp run
  -- the query
  obtain ⟨s5, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨is4, e5, blocks5, instrs4⟩ := emit_set emitRun active row3At
  obtain ⟨b5, e5'⟩ : ∃ b, s5 = { state with val_types := v4, blocks := b } := ⟨_, e5⟩
  subst e5'
  dsimp only at blocks5
  have inside3 : current.val < b3.val.length := by rw [blocks3, List.length_set]; exact inside2
  have len5 : b5.val.length = state.blocks.val.length := by
    rw [blocks5, List.length_set, blocks3, List.length_set, blocks2, List.length_set, blocks1, List.length_set]
  -- the two fresh rows
  obtain ⟨⟨nif, s6⟩, nRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e6, nifVal, blocks6⟩ := LiftExcEdge.new_block_row nRun (by dsimp only; omega)
  obtain ⟨b6, e6'⟩ : ∃ b, s6 = { state with val_types := v4, blocks := b } := ⟨_, e6⟩
  subst e6'
  dsimp only at nifVal blocks6
  rw [len5] at nifVal
  obtain ⟨⟨cont, s7⟩, cRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e7, contVal, blocks7⟩ := LiftExcEdge.new_block_row cRun
    (by dsimp only; rw [blocks6, List.length_append, len5]; simp; omega)
  obtain ⟨b7, e7'⟩ : ∃ b, s7 = { state with val_types := v4, blocks := b } := ⟨_, e7⟩
  subst e7'
  dsimp only at contVal blocks7
  -- close the open row with the branch, then `nif` with the apply
  obtain ⟨s8, t1Run, run⟩ := (bind_eq_ok _ _ _).mp run
  have row7At : b7.val[current.val]? = some { row with instrs := is4 } := by
    rw [blocks7, blocks6, List.append_assoc, List.getElem?_append_left (by rw [len5]; exact inside), blocks5,
      List.getElem?_set_self inside3]
  obtain ⟨e8, blocks8⟩ := terminate_set t1Run active row7At
  obtain ⟨b8, e8'⟩ : ∃ b, s8 = { state with val_types := v4, blocks := b, cur := none } := ⟨_, e8⟩
  subst e8'
  dsimp only at blocks8
  obtain ⟨s9, t2Run, run⟩ := (bind_eq_ok _ _ _).mp run
  have nifAt : b8.val[nif.val]? = some (LiftExcEdge.newRow nif) := by
    rw [blocks8, List.getElem?_set_ne (by omega), blocks7, blocks6, List.append_assoc,
      List.getElem?_append_right (by rw [len5]; omega), len5, nifVal]
    simp
  obtain ⟨e9, blocks9⟩ := terminate_set t2Run rfl nifAt
  obtain ⟨b9, e9'⟩ : ∃ b, s9 = { state with val_types := v4, blocks := b, cur := none } := ⟨_, e9⟩
  subst e9'
  dsimp only at blocks9
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  refine ⟨ids, mv, fv, av, loaded, _, alloc.slice.Slice.into_vec y, alloc.slice.Slice.into_vec y1, nif, cont, is4, xRun, arityVal, mvEq, ?_, ?_, ?_, ?_, ?_, ?_,
    nifVal, ?_, rfl, ?_, ?_⟩
  · rw [fvEq, types1]; simp; omega
  · rw [avEq, types2, types1]; simp; omega
  · rw [loadedEq, types3, types2, types1]; simp; omega
  · simp only [lift] at yRun; obtain rfl := (Result.ok_injective yRun).symm; rfl
  · simp only [lift] at y1Run; obtain rfl := (Result.ok_injective y1Run).symm; rfl
  · rw [instrs4, instrs3, instrs2, instrs1]; simp
  · rw [contVal, blocks6, List.length_append, len5]; simp
  · rw [types4, types3, types2, types1]; simp
  · rw [blocks9, blocks8, blocks7, blocks6, blocks5, blocks3, blocks2, blocks1]
    simp [List.set_append, List.set_set, List.length_set, inside, nifVal]

/-! ## The unloaded run (NIFSTART-PLACED (b), machine level)

With no NIF loaded, the source `nif_start` steps to the next instruction with no event, and the
target's five rows (three constant moves, the `nifStart` query writing `false`, the `Branch`) run
silently into the `no` edge. -/

section Run

variable {World : Type}

open Spec FullMachine
open BeamcProofs.Sim.BeamToSsa.LiftBranchTrace (Prefix)

/-- The source `nif_start` of a stub whose NIF is not loaded falls through with no event. -/
theorem source_unloaded {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s : State World}
    {modAtom funAtom : Nat} {args : List FullBeam.Src}
    (fetched : source.fetch s.frame.point = some (.reference (.nifStart modAtom funAtom args)))
    (unloaded : nifLoadedAt runtime s.process.world (.atom modAtom) (.atom funAtom) (.int args.length) = false) :
    LiftGuard.sourceStep runtime source s = .next [] s.advance := by
  rw [LiftGuard.source_fetch_reference runtime source s fetched]
  simp [FullBeam.exec, unloaded]

private theorem process_same (s : State World) : s.process = { s.process with reds := s.process.reds } := by
  cases s.process; rfl

/-- A constant move row is a silent step. -/
theorem move_step {runtime : Runtime World} {program : LiftSsaExt.Program} {s : State World}
    {value : FullVal} {dst : Nat}
    (atCode : program.fetch s.frame.point = some (.reference (.prim ⟨.move, [.constant value], [dst], none⟩))) :
    LiftSsaExt.step runtime program s = .next [] (s.advance.withRegs (s.frame.regs.write dst value)) :=
  (LiftSsaExt.step_of_fetch runtime program s atCode).trans rfl

/-- The `nifStart` row of a stub whose NIF is not loaded writes `false` and falls through. -/
theorem nifStart_step {runtime : Runtime World} {program : LiftSsaExt.Program} {s : State World}
    {modOp funOp arityOp : FullSsa.Operand} {args : List FullSsa.Operand} {dst : Nat}
    {modVal funVal arityVal : FullVal}
    (atCode : program.fetch s.frame.point =
      some (.reference (.ext (.nifStart modOp funOp arityOp args [dst] false))))
    (readM : modOp.read s.frame.regs = some modVal) (readF : funOp.read s.frame.regs = some funVal)
    (readA : arityOp.read s.frame.regs = some arityVal)
    (unloaded : nifLoadedAt runtime s.process.world modVal funVal arityVal = false) :
    LiftSsaExt.step runtime program s = .next [] (s.advance.withRegs (s.frame.regs.write dst (.bool false))) := by
  have ran : FullSsa.exec runtime program.tables s (.ext (.nifStart modOp funOp arityOp args [dst] false)) =
      .next [] (s.advance.withRegs (s.frame.regs.write dst (.bool false))) := by
    simp [FullSsa.exec, FullSsa.execExt, FullSsa.execNifStart, readM, readF, readA, unloaded,
      FullSsa.bindResults, FullSsa.nifFalse]
  rw [LiftSsaExt.step_of_fetch runtime program s atCode]
  simp only [LiftSsaExt.exec, ran]
  exact LiftSsaExt.Program.finishTailCall_keeps_stack program s _ _ _ rfl

/-- **The unloaded run of the query rows.** From the first constant row, the three moves, the query
and the `Branch` on its result run silently, through the `no` edge. -/
theorem query_run {runtime : Runtime World} {program : LiftSsaExt.Program} {s : State World}
    {m f a : FullVal} {dm df da dl : Nat} {modOp funOp arityOp : FullSsa.Operand}
    {args : List FullSsa.Operand} {yes no : FullSsa.Edge} {writes : List (Nat × FullVal)}
    (moveM : program.fetch s.frame.point = some (.reference (.prim ⟨.move, [.constant m], [dm], none⟩)))
    (moveF : program.fetch { s.frame.point with pc := s.frame.point.pc + 1 } =
      some (.reference (.prim ⟨.move, [.constant f], [df], none⟩)))
    (moveA : program.fetch { s.frame.point with pc := s.frame.point.pc + 2 } =
      some (.reference (.prim ⟨.move, [.constant a], [da], none⟩)))
    (query : program.fetch { s.frame.point with pc := s.frame.point.pc + 3 } =
      some (.reference (.ext (.nifStart modOp funOp arityOp args [dl] false))))
    (branch : program.fetch { s.frame.point with pc := s.frame.point.pc + 4 } =
      some (.reference (.control (.condBr (.param (dl + 1)) yes no))))
    (readM : modOp.read (((s.frame.regs.write dm m).write df f).write da a) = some m)
    (readF : funOp.read (((s.frame.regs.write dm m).write df f).write da a) = some f)
    (readA : arityOp.read (((s.frame.regs.write dm m).write df f).write da a) = some a)
    (unloaded : nifLoadedAt runtime s.process.world m f a = false)
    (edge : no.arguments.mapM (fun (d, operand) =>
      (operand.read ((((s.frame.regs.write dm m).write df f).write da a).write dl (.bool false))).map (d, ·)) =
        some writes) :
    ∃ trace finish, Prefix runtime program s finish trace ∧
      EmissionSpan (LiftSsaExt.step runtime program) s trace finish ∧
      finish.frame =
        { s.frame with
          point := { s.frame.point with pc := no.target }
          regs := writes.foldl (fun regs (d, value) => regs.write d value)
            ((((s.frame.regs.write dm m).write df f).write da a).write dl (.bool false)) } := by
  let s1 := s.advance.withRegs (s.frame.regs.write dm m)
  let s2 := s1.advance.withRegs (s1.frame.regs.write df f)
  let s3 := s2.advance.withRegs (s2.frame.regs.write da a)
  let s4 := s3.advance.withRegs (s3.frame.regs.write dl (.bool false))
  have step1 : LiftSsaExt.step runtime program s = .next [] s1 := move_step moveM
  have step2 : LiftSsaExt.step runtime program s1 = .next [] s2 := move_step (by
    simpa [s1, State.advance, State.atPc, State.withRegs] using moveF)
  have step3 : LiftSsaExt.step runtime program s2 = .next [] s3 := move_step (by
    simpa [s2, s1, State.advance, State.atPc, State.withRegs, Nat.add_assoc] using moveA)
  have step4 : LiftSsaExt.step runtime program s3 = .next [] s4 := nifStart_step (by
      simpa [s3, s2, s1, State.advance, State.atPc, State.withRegs, Nat.add_assoc] using query)
    (by simpa [s3, s2, s1, State.advance, State.atPc, State.withRegs] using readM)
    (by simpa [s3, s2, s1, State.advance, State.atPc, State.withRegs] using readF)
    (by simpa [s3, s2, s1, State.advance, State.atPc, State.withRegs] using readA)
    (by simpa [s3, s2, s1, State.advance, State.atPc, State.withRegs] using unloaded)
  have atBranch : program.fetch s4.frame.point = some (.reference (.control (.condBr (.param (dl + 1)) yes no))) := by
    simpa [s4, s3, s2, s1, State.advance, State.atPc, State.withRegs, Nat.add_assoc] using branch
  have tested : (FullSsa.Operand.param (dl + 1)).read s4.frame.regs = some (.bool false) := by
    simp [s4, State.withRegs, State.advance, State.atPc, FullSsa.Operand.read, RegFile.write]
  have stepping := LiftBranchTrace.branch_execution (runtime := runtime) atBranch tested
  simp only [Bool.false_eq_true, ↓reduceIte] at stepping
  have ready : LiftBranchTrace.EdgeWrites s4 no writes := by
    simpa [LiftBranchTrace.EdgeWrites, s4, s3, s2, s1, State.advance, State.atPc, State.withRegs] using edge
  obtain ⟨trace, finish, jumped, frameEq, ran⟩ := LiftBranchTrace.edge_execution ready stepping
  have silentSteps : BeamcProofs.Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime program) s [] s4 :=
    .next step1 (.next step2 (.next step3 (.next step4 (.refl _))))
  have head : Prefix runtime program s s4 [] :=
    ⟨silentSteps, rfl, rfl, process_same s, rfl, rfl⟩
  refine ⟨[] ++ trace, finish, head.append jumped, ?_, ?_⟩
  · exact .emit step1 ((BeamcProofs.Opt.Extracted.ProgramSimulation.Steps.next step2 (.next step3 (.next step4 (.refl _)))).append
      jumped.steps) (by simpa using jumped.silent)
  · rw [frameEq]
    simp [LiftBranchTrace.writeEdge, s4, s3, s2, s1, State.advance, State.atPc, State.withRegs]

end Run

/-! ## The rows at a placed `nif_start`

At a frame placement on `nif_start` the dispatch is `lift_nif_start`'s (`dispatch_nif_start`); the
placed row's emitted form is the prefix row with the query rows and the `Branch` (it is closed by
the dispatch, `LiftClosedRows.closed_row_final`), the `nif` row is final too, and the cursor stands
on the fresh `cont` row (`placed_rows`). -/

section Placed

open BeamcProofs.Sim.BeamToSsa.LiftMixed

open BeamcProofs.Sim.BeamToSsa.LiftF0Rows in
/-- The dispatch of `nif_start` (179) is `lift_nif_start`'s. -/
theorem dispatch_nif_start {state after : FnLift} {input : LiftInput} {idx b skip : Usize}
    {ins : beam.BeamInstr} (found : input.m.code.val[idx.val]? = some ins) (opcode : ins.opcode = 179#u16)
    (run : FnLift.lift_instr state input idx b = ok (.Ok skip, after)) :
    FnLift.lift_nif_start state input idx = ok (.Ok (), after) ∧ skip.val = 0 := by
  unfold FnLift.lift_instr at run
  obtain ⟨ins', indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, insEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexed
  have atIdx : input.m.code.val[idx.val]? = some ins' := by
    rw [insEq]; exact List.getElem?_eq_getElem inside
  obtain rfl := Option.some.inj (atIdx.symm.trans found)
  rw [opcode] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, metaRun, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.lift_metadata at metaRun
  reduce_at metaRun
  obtain ⟨⟨r', s2⟩, nifRun, metaRun⟩ := (bind_eq_ok _ _ _).mp metaRun
  cases r' with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at metaRun
    obtain ⟨rfl, rfl⟩ := metaRun
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at metaRun
    obtain ⟨rfl, rfl⟩ := metaRun
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨nifRun, rfl⟩

/-- The rows before an emission position include every row of the function's start. -/
theorem start_rows_le {core : ssa.SsaProgram} [ProgOf core] {f : ssa.SsaFunction} (lifted : LinkedLift core f)
    {block index : Usize} {state : FnLift} (emission : lifted.emitsIn block index state) :
    lifted.start.blocks.val.length ≤ state.blocks.val.length := by
  obtain ⟨_, blockIn, blockOut, start, finish, path, run, _, suffix, started, before, after, last⟩ := emission
  obtain ⟨number, numberAt, cursor, sameRows⟩ := LiftClosedRows.block_start_cursor started
  have walked := (LiftEmissionGrowth.emission_steps_grow before).rows.length_le
  have prefixRows := (LiftEmissionGrowth.function_steps_grow path).2.2.length_le
  dsimp only at walked prefixRows
  rw [sameRows] at walked
  omega

/-- **The rows of a placed `nif_start`.** -/
theorem placed_rows {core : ssa.SsaProgram} [ProgOf core] {s t : Spec.FullMachine.Frame}
    (site : FramePlacement core s t) {stop skip : Usize} {after : FnLift}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (run : FnLift.lift_nif_start site.state site.lifted.input site.bytecode = ok (.Ok (), after))
    (narrow : site.state.fi.arity.val < 256) (noHandler : site.state.hstack.val = [])
    (valsFit : site.state.val_types.val.length + 4 < 2 ^ 32)
    (rowsFit : site.state.blocks.val.length + 2 < 2 ^ 32)
    (fits : site.lifted.emitted.blocks.val.length < 2 ^ 32) :
    ∃ (ids : alloc.vec.Vec ssa.ValId) (mv fv av loaded : ssa.ValId) (arity : I64)
      (dsts args : alloc.vec.Vec ssa.ValId) (nif cont : U32) (instrs : alloc.vec.Vec ssa.SsaInstr),
      FnLift.x_args site.state site.lifted.input site.state.fi.arity site.bytecode = ok (.Ok ids) ∧
      arity.val = site.state.fi.arity.val ∧
      mv.val = site.state.val_types.val.length ∧ fv.val = mv.val + 1 ∧ av.val = mv.val + 2 ∧
      loaded.val = mv.val + 3 ∧ dsts.val = [loaded] ∧ args.val = [mv, fv, av] ∧
      instrs.val = site.prefixRow.instrs.val ++ [.ConstAtom mv site.lifted.input.mc.mod_atom,
        .ConstAtom fv site.state.fi.fun_atom, .ConstSmall av arity, .Prim dsts .NifStart args none] ∧
      nif.val = site.state.blocks.val.length ∧ cont.val = site.state.blocks.val.length + 1 ∧
      after = { site.state with val_types := after.val_types, blocks := after.blocks, cur := some cont } ∧
      after.val_types.val = site.state.val_types.val ++ [.Term, .Term, .Term, .Bool] ∧
      site.original =
        { site.prefixRow with instrs, term := .Branch loaded nif (alloc.vec.Vec.new _) cont (alloc.vec.Vec.new _) } ∧
      site.lifted.emitted.blocks.val[nif.val]? = some { LiftExcEdge.newRow nif with term := .TailCallApply mv fv ids } ∧
      after.blocks.val[cont.val]? = some (LiftExcEdge.newRow cont) ∧
      ∃ contRow, site.lifted.emitted.blocks.val[cont.val]? = some contRow := by
  obtain ⟨ids, mv, fv, av, loaded, arity, dsts, args, nif, cont, instrs, xRun, arityVal, mvEq, fvEq, avEq,
    loadedEq, dstsEq, argsEq, instrsEq, nifVal, contVal, afterEq, typesEq, blocksEq⟩ :=
    lift_nif_start_query run narrow noHandler site.active site.prefixAt valsFit rowsFit
  have inside := (List.getElem?_eq_some_iff.mp site.prefixAt).1
  have afterLen : after.blocks.val.length = site.state.blocks.val.length + 2 := by
    rw [blocksEq]; simp
  have curAfter : after.cur = some cont := by rw [afterEq]
  have away : ∀ c : U32, c.val ≠ cont.val → after.cur ≠ some c := by
    intro c ne same
    rw [curAfter] at same
    exact ne (congrArg UScalar.val (Option.some.inj same)).symm
  -- the placed row is closed
  have curRow : after.blocks.val[site.current.val]? = some
      { site.prefixRow with instrs, term := .Branch loaded nif (alloc.vec.Vec.new _) cont (alloc.vec.Vec.new _) } := by
    rw [blocksEq, List.getElem?_append_left (by simpa using inside), List.getElem?_set_self inside]
  have currentFinal := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch
    (away site.current (by omega)) (by omega) fits
  rw [site.originalAt, curRow] at currentFinal
  -- the `nif` row is final
  have startLe := start_rows_le site.lifted site.emission
  have nifAfter : after.blocks.val[nif.val]? = some { LiftExcEdge.newRow nif with term := .TailCallApply mv fv ids } := by
    rw [blocksEq, List.getElem?_append_right (by simp [nifVal]), nifVal]
    simp
  have nifFinal := LiftClosedRows.row_final (current := nif) site.lifted site.emission (.inr (by omega))
    site.active stopAt within dispatch (away nif (by omega)) (by omega) fits
  rw [nifAfter] at nifFinal
  -- the `cont` row
  have contAfter : after.blocks.val[cont.val]? = some (LiftExcEdge.newRow cont) := by
    rw [blocksEq, List.getElem?_append_right (by simp [contVal]), contVal]
    simp
  obtain ⟨_, _, emissionAfter⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨contRow, contAt, _, _⟩ := (site.lifted.emitsIn_retained emissionAfter).1 _ _ contAfter
  exact ⟨ids, mv, fv, av, loaded, arity, dsts, args, nif, cont, instrs, xRun, arityVal, mvEq, fvEq, avEq,
    loadedEq, dstsEq, argsEq, instrsEq, nifVal, contVal, afterEq, typesEq, Option.some.inj currentFinal,
    nifFinal, contAfter, contRow, contAt⟩

end Placed

/-! ## The linked query rows at a placed `nif_start` -/

section Fetch

open BeamcProofs.Sim.BeamToSsa.LiftMixed
open private operation smallValue valueType from BeamcProofs.Opt.Extracted.CoreToFullSsa
open Spec FullMachine BeamcProofs.Opt.Extracted

variable {funIndex : Option CoreToFullSsa.FunIndexTable}

/-- **The four query rows the target fetches at a placed `nif_start`**: the three constant moves and
the `nifStart` row on the stub's arguments (`nifArgs`), at the placement and the next three PCs. -/
theorem placed_fetch {core : ssa.SsaProgram} [ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {mv fv av loaded : ssa.ValId} {arity : I64} {dsts args : alloc.vec.Vec ssa.ValId} {nif cont : U32}
    {instrs : alloc.vec.Vec ssa.SsaInstr}
    (dstsEq : dsts.val = [loaded]) (argsEq : args.val = [mv, fv, av])
    (instrsEq : instrs.val = site.prefixRow.instrs.val ++ [.ConstAtom mv site.lifted.input.mc.mod_atom,
        .ConstAtom fv site.state.fi.fun_atom, .ConstSmall av arity, .Prim dsts .NifStart args none])
    (shape : site.original =
        { site.prefixRow with instrs, term := .Branch loaded nif (alloc.vec.Vec.new _) cont (alloc.vec.Vec.new _) })
    (avTerm : site.fn.val_types.val[av.val]? = some .Term)
    (loadedBool : site.fn.val_types.val[loaded.val]? = some .Bool) :
    program.fetch t.point = some (.reference (.prim ⟨.move,
        [.constant (.atom site.lifted.input.mc.mod_atom.val)], [CoreToFullSsa.slot site.entry.params.val mv], none⟩)) ∧
    program.fetch { t.point with pc := t.point.pc + 1 } = some (.reference (.prim ⟨.move,
        [.constant (.atom site.state.fi.fun_atom.val)], [CoreToFullSsa.slot site.entry.params.val fv], none⟩)) ∧
    program.fetch { t.point with pc := t.point.pc + 2 } = some (.reference (.prim ⟨.move,
        [.constant (.int arity.val)], [CoreToFullSsa.slot site.entry.params.val av], none⟩)) ∧
    program.fetch { t.point with pc := t.point.pc + 3 } = some (.reference (.ext (.nifStart
        (CoreToFullSsa.operand site.entry.params.val mv) (CoreToFullSsa.operand site.entry.params.val fv)
        (CoreToFullSsa.operand site.entry.params.val av)
        (((CoreToFullSsa.nifArgs site.fn [loaded]).getD site.entry.params.val).map
          (CoreToFullSsa.operand site.entry.params.val))
        [CoreToFullSsa.slot site.entry.params.val loaded] false))) := by
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  have emitted : ∀ (i : Nat) (instruction : ssa.SsaInstr),
      [ssa.SsaInstr.ConstAtom mv site.lifted.input.mc.mod_atom, .ConstAtom fv site.state.fi.fun_atom,
        .ConstSmall av arity, .Prim dsts .NifStart args none][i]? = some instruction →
      site.original.instrs.val[site.prefixRow.instrs.val.length + i]? = some instruction := by
    intro i instruction listed
    rw [shape]
    show instrs.val[_]? = _
    rw [instrsEq, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact listed
  obtain ⟨b0, l0, f0⟩ := site.fetch_data_instruction projected located fits (emitted 0 _ rfl)
    (by simp [ssa.verify.instr_edge])
  rw [LiftSsaExt.Program.lower_reference (body := .prim ⟨.move, [.constant (.atom site.lifted.input.mc.mod_atom.val)],
      [CoreToFullSsa.slot site.entry.params.val mv], none⟩) (by simp [CoreToFullSsa.instr, operation])
    (by simp [ssa.verify.instr_edge])] at l0
  obtain ⟨b1, l1, f1⟩ := site.fetch_data_instruction projected located fits (emitted 1 _ rfl)
    (by simp [ssa.verify.instr_edge])
  rw [LiftSsaExt.Program.lower_reference (body := .prim ⟨.move, [.constant (.atom site.state.fi.fun_atom.val)],
      [CoreToFullSsa.slot site.entry.params.val fv], none⟩) (by simp [CoreToFullSsa.instr, operation])
    (by simp [ssa.verify.instr_edge])] at l1
  obtain ⟨b2, l2, f2⟩ := site.fetch_data_instruction projected located fits (emitted 2 _ rfl)
    (by simp [ssa.verify.instr_edge])
  rw [LiftSsaExt.Program.lower_reference (body := .prim ⟨.move, [.constant (.int arity.val)],
      [CoreToFullSsa.slot site.entry.params.val av], none⟩)
    (by simp [CoreToFullSsa.instr, operation, smallValue, valueType, avTerm])
    (by simp [ssa.verify.instr_edge])] at l2
  obtain ⟨b3, l3, f3⟩ := site.fetch_data_instruction projected located fits (emitted 3 _ rfl)
    (by simp [ssa.verify.instr_edge])
  obtain rfl := (Option.some.inj l0).symm
  obtain rfl := (Option.some.inj l1).symm
  obtain rfl := (Option.some.inj l2).symm
  cases program with
  | reference p =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at l3
  | extended tables blocks =>
    rw [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr_nifStart_query (boxed := false) argsEq
      (by simp [CoreToFullSsa.boolRep, dstsEq, loadedBool])] at l3
    obtain rfl := (Option.some.inj l3).symm
    refine ⟨by simpa using f0, f1, f2, ?_⟩
    simpa [dstsEq] using f3

/-- **The linked `Branch` of a placed `nif_start`**: the row after the four query rows is the
`condBr` on `loaded`, whose `no` edge enters the compacted `cont` row with no arguments. -/
theorem placed_branch {core : ssa.SsaProgram} [ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports}
    {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {loaded : ssa.ValId} {nif cont : U32} {instrs : alloc.vec.Vec ssa.SsaInstr} {tail : List ssa.SsaInstr}
    (tailLen : tail.length = 4) (instrsEq : instrs.val = site.prefixRow.instrs.val ++ tail)
    (shape : site.original =
        { site.prefixRow with instrs, term := .Branch loaded nif (alloc.vec.Vec.new _) cont (alloc.vec.Vec.new _) })
    {contRow : ssa.SsaBlock} (contAt : site.lifted.emitted.blocks.val[cont.val]? = some contRow) :
    ∃ (yes : FullSsa.Edge) (newNo : U32),
      newNo.val = LiftNumbering.reachableRank site.visited.val cont.val ∧
      program.fetch { t.point with pc := t.point.pc + 4 } =
        some (.reference (.control (.condBr (CoreToFullSsa.operand site.entry.params.val loaded) yes
          ⟨CoreToFullSsa.blockPc site.fn site.base newNo.val, []⟩))) := by
  have rawTerm : site.original.term =
      .Branch loaded nif (alloc.vec.Vec.new _) cont (alloc.vec.Vec.new _) := by rw [shape]
  have rawBody : site.original.instrs.val = site.prefixRow.instrs.val ++ tail := by
    rw [shape]; exact instrsEq
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, mapped, final, header, _, rank, remap, finalAt, _, _, termAt, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have contReached := (site.branch_reached rawTerm).2
  obtain ⟨contId, _, _, _, contIds, contRank, _⟩ := retained _ _ contAt contReached
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have contInside := (List.getElem?_eq_some_iff.mp contAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  rw [denseEq, site.rowAt] at finalAt
  obtain rfl := Option.some.inj finalAt
  have keepTerm := remap.2.2.2
  rw [rawTerm] at keepTerm
  obtain ⟨newYes, newNo, yesIds, noIds, remapped⟩ := LiftEdges.remap_branch keepTerm
  have noNumber : newNo = contId := by
    rw [BeamcProofs.Ssa.deref_val] at noIds
    exact Option.some.inj (noIds.symm.trans contIds)
  have termEq : site.row.term =
      .Branch loaded newYes (alloc.vec.Vec.new ssa.ValId) newNo (alloc.vec.Vec.new ssa.ValId) :=
    termAt.trans remapped
  obtain ⟨entry, rest, entryAt, loweredTail, fetchedTail, _⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed located site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  rw [termEq] at loweredTail
  simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term] at loweredTail
  obtain ⟨yes, yesEdge, rest'⟩ := Option.bind_eq_some_iff.mp loweredTail
  obtain ⟨no, noEdge, tailEq⟩ := Option.bind_eq_some_iff.mp rest'
  obtain rfl := Option.some.inj tailEq
  have noShape : no = ⟨CoreToFullSsa.blockPc site.fn site.base newNo.val, []⟩ := by
    unfold CoreToFullSsa.edge at noEdge
    obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.mp noEdge
    split at h
    · obtain rfl := Option.some.inj h
      simp
    · cases h
  subst noShape
  have offsetEq : site.offset + 4 = site.row.instrs.val.length := by
    have := site.offsetEq
    have lower := site.widthLower
    have upper := site.widthUpper
    have origLen : site.original.instrs.val.length = site.prefixRow.instrs.val.length + 4 := by
      rw [rawBody, List.length_append, tailLen]
    omega
  refine ⟨yes, newNo, ?_, ?_⟩
  · rw [noNumber, contRank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  · rw [site.targetPc]
    simp only
    rw [Nat.add_assoc, offsetEq]
    exact fetchedTail

end Fetch

/-! ## The unloaded `nif_start` at a placement (`LocalStepSite.quietAdvance`) -/

section Site

open BeamcProofs.Sim.BeamToSsa.LiftMixed
open Spec FullMachine BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa.LiftBranchTrace (Prefix)
open private steps_of_segment from BeamcProofs.Sim.BeamToSsa.LiftMixed

variable {World : Type}

/-- Writing the slot of a value allocated after every live binding keeps `RegistersAgree`. -/
theorem registers_write_unbound {state : FnLift} {entry : List ssa.ValId} {source target : RegFile}
    (agree : LiftFrame.RegistersAgree state entry source target)
    (below : LiftReadPrefix.RegistersBelow state) {id : ssa.ValId}
    (fresh : state.val_types.val.length ≤ id.val) (value : FullVal) :
    LiftFrame.RegistersAgree state entry source (target.write (CoreToFullSsa.slot entry id) value) := by
  have away : ∀ (j : Nat) (b : ssa.ValId), state.regs.val[j]? = some (some b) →
      CoreToFullSsa.slot entry b ≠ CoreToFullSsa.slot entry id := by
    intro j b bound same
    have equal := CoreToFullSsa.slot_injective _ same
    have small := below j b bound
    rw [equal] at small
    omega
  refine ⟨fun i hi b bound => ?_, fun i hi b bound => ?_, agree.x_defined, agree.y_defined,
    fun i hi b bound => ?_, agree.f_defined⟩
  · rw [agree.x_agree i hi b bound]
    unfold RegFile.write
    rw [if_neg (Ne.symm (away _ b bound))]
  · rw [agree.y_agree i hi b bound]
    unfold RegFile.write
    rw [if_neg (Ne.symm (away _ b bound))]
  · rw [agree.f_agree i hi b bound]
    unfold RegFile.write
    rw [if_neg (Ne.symm (away _ b bound))]

/-- **NIFSTART-PLACED (b): the unloaded `nif_start` at a placement.** With no NIF loaded for the
stub, the source steps to the next instruction with no event; the target runs the three constant
moves, the query (writing `false`) and the `Branch` into the fresh `cont` row, then the row's header,
and stands at the successor's placement on `cont` (`fresh_row_reached`). -/
theorem placed_unloaded {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 179#u16)
    (narrow : site.state.fi.arity.val < 256) (noHandler : site.state.hstack.val = [])
    (valsFit : site.state.val_types.val.length + 4 < 2 ^ 32)
    (rowsFit : site.state.blocks.val.length + 2 < 2 ^ 32)
    (sourceStep : LiftGuard.sourceStep runtime source s = .next [] s.advance)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (unloaded : nifLoadedAt runtime t.process.world (.atom site.lifted.input.mc.mod_atom.val)
      (.atom site.state.fi.fun_atom.val) (.int (site.state.fi.arity.val : Int)) = false) :
    LocalStepSite runtime source program s t site := by
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨run, skipZero⟩ := dispatch_nif_start found opcode dispatch
  obtain ⟨ids, mv, fv, av, loaded, arity, dsts, args, nif, cont, instrs, _, arityVal, mvEq, fvEq, avEq,
    loadedEq, dstsEq, argsEq, instrsEq, _, _, afterEq, typesEq, shape, _, contAfter, contRow, contAt⟩ :=
    placed_rows site stopAt within dispatch run narrow noHandler valsFit rowsFit bounded
  -- the value types of the query rows
  obtain ⟨types, _⟩ :=
    BeamcProofs.Top.LiftHopGeneric.dispatch_kept site.lifted site.emission site.active stopAt within dispatch
  have typeAt : ∀ (k : Nat) (ty : ssa.ValType), after.val_types.val[k]? = some ty →
      site.fn.val_types.val[k]? = some ty := by
    intro k ty h
    obtain ⟨rest, eq⟩ := types
    rw [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
    exact h
  have avTerm := typeAt av.val .Term (by rw [typesEq, avEq, mvEq]; simp)
  have loadedBool := typeAt loaded.val .Bool (by rw [typesEq, loadedEq, mvEq]; simp)
  -- the five linked rows
  obtain ⟨f0, f1, f2, f3⟩ := placed_fetch site projected unique fits dstsEq argsEq instrsEq shape avTerm loadedBool
  obtain ⟨yes, newNo, noRank, branchAt⟩ := placed_branch site projected unique fits
    (tail := [.ConstAtom mv site.lifted.input.mc.mod_atom, .ConstAtom fv site.state.fi.fun_atom,
      .ConstSmall av arity, .Prim dsts .NifStart args none]) rfl instrsEq shape contAt
  -- the run into `cont`
  have slotNe : ∀ a b : ssa.ValId, a.val ≠ b.val →
      CoreToFullSsa.slot site.entry.params.val a ≠ CoreToFullSsa.slot site.entry.params.val b :=
    fun a b ne same => ne (congrArg (·.val) (CoreToFullSsa.slot_injective _ same))
  have n1 := slotNe mv fv (by omega)
  have n2 := slotNe mv av (by omega)
  have n3 := slotNe fv av (by omega)
  have unloaded' : nifLoadedAt runtime t.process.world (.atom site.lifted.input.mc.mod_atom.val)
      (.atom site.state.fi.fun_atom.val) (.int arity.val) = false := by
    rw [arityVal]; exact unloaded
  obtain ⟨trace, finish, setup, span, frameEq⟩ := query_run (runtime := runtime) (s := t)
    (yes := yes) (no := ⟨CoreToFullSsa.blockPc site.fn site.base newNo.val, []⟩) (writes := [])
    f0 f1 f2 f3 branchAt
    (by simp [CoreToFullSsa.operand, FullSsa.Operand.read, RegFile.write, n1, n2, n3,
      Ne.symm n1, Ne.symm n2, Ne.symm n3])
    (by simp [CoreToFullSsa.operand, FullSsa.Operand.read, RegFile.write, n1, n2, n3,
      Ne.symm n1, Ne.symm n2, Ne.symm n3])
    (by simp [CoreToFullSsa.operand, FullSsa.Operand.read, RegFile.write, n1, n2, n3,
      Ne.symm n1, Ne.symm n2, Ne.symm n3])
    unloaded' rfl
  -- the successor placement on `cont`
  have afterRegs : after.regs = site.state.regs := by rw [afterEq]
  have afterLay : after.lay = site.state.lay := by rw [afterEq]
  have afterHstack : after.hstack = site.state.hstack := by rw [afterEq]
  have moved : after.cur = some cont := by rw [afterEq]
  have below : LiftReadPrefix.RegistersBelow site.state := site.lifted.emitsIn_names site.emission
  have registers : LiftFrame.RegistersAgree after site.entry.params.val
      (s.atPc (s.frame.point.pc + 1)).frame.regs finish.frame.regs := by
    rw [frameEq]
    simp only [List.foldl_nil]
    have kept := site.registers
    have w1 := registers_write_unbound kept below (id := mv) (by omega) (.atom site.lifted.input.mc.mod_atom.val)
    have w2 := registers_write_unbound w1 below (id := fv) (by omega) (.atom site.state.fi.fun_atom.val)
    have w3 := registers_write_unbound w2 below (id := av) (by omega) (.int arity.val)
    have w4 := registers_write_unbound w3 below (id := loaded) (by omega) (.bool false)
    exact w4.transport (by rw [afterRegs]) (by rw [afterLay])
  have sized : LiftFrame.RegistersSized after := by
    have w := site.registerWidth
    unfold LiftFrame.RegistersSized at w ⊢
    rw [afterRegs, afterLay]
    exact w
  have handlers : FrameHandlersAgree site.context after (s.atPc (s.frame.point.pc + 1)).frame finish.frame := by
    rw [frameEq, afterEq]
    exact site.handlers
  have contReached := (site.branch_reached (by rw [shape])).2
  obtain ⟨dense, final, count, denseRank, _, path, destination⟩ :=
    site.fresh_row_reached projected unique fits stopAt within dispatch moved contAfter rfl contReached
      (s' := (s.atPc (s.frame.point.pc + 1)).frame) (u := finish.frame)
      (fun next step => by
        rw [step, show skip.val = 0 from skipZero]
        simpa [State.atPc] using nextPc)
      site.sourceMod registers sized handlers
  have sameNumber : newNo.val = dense.val := noRank.trans denseRank.symm
  have startEq : finish.frame =
      { finish.frame with point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val⟩ } := by
    rw [frameEq]
    have point := site.targetPc
    simp only at point ⊢
    rw [point, sameNumber]
  obtain ⟨tail, last, segment, silent, frameAt, stack, process⟩ := path.run runtime finish startEq
  have landed : Prefix runtime program finish last tail :=
    ⟨steps_of_segment segment, silent, stack, process, by rw [frameAt], by rw [frameAt]⟩
  exact .quietAdvance sourceStep (setup.append landed) (span.after (steps_of_segment segment) silent)
    (by rw [frameAt]; exact destination)

end Site

end BeamcProofs.Top.LiftNifStart
