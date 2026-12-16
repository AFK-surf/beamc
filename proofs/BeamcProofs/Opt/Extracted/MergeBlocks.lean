import BeamcProofs.Opt.Extracted.RemoveUnreachable

namespace BeamcProofs.Opt.Extracted.MergeBlocks

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (spec_iff_ok bind_eq_ok vidx_ok push_ok add1_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private theorem clone_vec {α : Type} (inst : core.clone.Clone α)
    (identity : ∀ x : α, inst.clone x = ok x) (v : alloc.vec.Vec α) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s, copied, same⟩ := (spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := inst.clone) (fun x _ => identity x))
  subst s
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone inst.clone v.slice) _ = _
  rw [copied, bind_ok]

theorem clone_vals (v : alloc.vec.Vec ssa.ValId) :
    alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone v = ok v :=
  clone_vec _ (fun _ => rfl) v

private theorem clone_switch_row (row : ssa.SwitchCase) :
    ssa.SwitchCase.Insts.CoreCloneClone.clone row = ok row := by
  cases row
  simp [ssa.SwitchCase.Insts.CoreCloneClone.clone, ssa.BlockId.Insts.CoreCloneClone.clone,
    ssa.SwitchKey.Insts.CoreCloneClone.clone, clone_vals, bind_ok]

theorem clone_term (term : ssa.SsaTerm) :
    ssa.SsaTerm.Insts.CoreCloneClone.clone term = ok term := by
  have casesCopy := clone_vec ssa.SwitchCase.Insts.CoreCloneClone clone_switch_row
  cases term <;> simp [ssa.SsaTerm.Insts.CoreCloneClone.clone,
    ssa.BlockId.Insts.CoreCloneClone.clone, ssa.ValId.Insts.CoreCloneClone.clone,
    ssa.FuncId.Insts.CoreCloneClone.clone, ssa.SwitchKind.Insts.CoreCloneClone.clone,
    clone_vals, casesCopy, core.clone.impls.CloneU64.clone, core.clone.impls.CloneU32.clone,
    lift, bind_ok]

private theorem clone_segment (segment : ssa.BsSegment) :
    ssa.BsSegment.Insts.CoreCloneClone.clone segment = ok segment := by
  have bytes := clone_vec core.clone.CloneU8 (fun _ => rfl)
  cases segment
  simp [ssa.BsSegment.Insts.CoreCloneClone.clone, ssa.BsKind.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneU32.clone, bytes, lift, bind_ok]

private theorem clone_opt {α : Type} (inst : core.clone.Clone α)
    (identity : ∀ v : α, inst.clone v = ok v) (value : Option α) :
    core.option.Option.Insts.CoreCloneClone.clone inst value = ok value := by
  cases value <;> simp [core.option.Option.Insts.CoreCloneClone.clone, identity, bind_ok]

private theorem clone_prim (op : ssa.PrimOp) : ssa.PrimOp.Insts.CoreCloneClone.clone op = ok op := by
  have bytes := clone_vec core.clone.CloneU8 (fun _ => rfl)
  have segments := clone_vec ssa.BsSegment.Insts.CoreCloneClone clone_segment
  have indices := clone_vec core.clone.CloneU32 (fun _ => rfl)
  cases op <;> simp [ssa.PrimOp.Insts.CoreCloneClone.clone,
    ssa.FloatOp.Insts.CoreCloneClone.clone, ssa.CmpOp.Insts.CoreCloneClone.clone,
    ssa.BsKind.Insts.CoreCloneClone.clone, ssa.IntBitOp.Insts.CoreCloneClone.clone,
    ssa.InlineBif.Insts.CoreCloneClone.clone,
    ssa.TypeTest.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone,
    core.clone.impls.CloneU32.clone, core.clone.impls.CloneBool.clone,
    ssa.RecordRef.Insts.CoreCloneClone.clone, ssa.RecordName.Insts.CoreCloneClone.clone,
    ssa.RecordScope.Insts.CoreCloneClone.clone, bytes, segments, indices, lift, bind_ok]

/-- Production cloning preserves every SSA instruction, including the
nested operands and metadata copied by code motion. -/
theorem clone_instr (instr : ssa.SsaInstr) :
    ssa.SsaInstr.Insts.CoreCloneClone.clone instr = ok instr := by
  have blocks := clone_opt ssa.BlockId.Insts.CoreCloneClone (fun _ => rfl)
  have vals := clone_opt ssa.ValId.Insts.CoreCloneClone (fun _ => rfl)
  cases instr <;> simp [ssa.SsaInstr.Insts.CoreCloneClone.clone,
    ssa.BlockId.Insts.CoreCloneClone.clone, ssa.ValId.Insts.CoreCloneClone.clone,
    ssa.FuncId.Insts.CoreCloneClone.clone, clone_prim, clone_vals,
    core.clone.impls.CloneU64.clone, core.clone.impls.CloneU32.clone,
    core.clone.impls.CloneI64.clone, core.clone.impls.CloneBool.clone, blocks, vals, lift, bind_ok]

theorem clone_block (block : ssa.SsaBlock) :
    ssa.SsaBlock.Insts.CoreCloneClone.clone block = ok block := by
  have copiedInstrs := clone_vec ssa.SsaInstr.Insts.CoreCloneClone clone_instr
  cases block
  simp [ssa.SsaBlock.Insts.CoreCloneClone.clone, ssa.BlockId.Insts.CoreCloneClone.clone,
    clone_vals, copiedInstrs, clone_term, bind_ok]

theorem clone_function (f : ssa.SsaFunction) :
    ssa.SsaFunction.Insts.CoreCloneClone.clone f = ok f := by
  have types := clone_vec ssa.ValType.Insts.CoreCloneClone (fun ty => by cases ty <;> rfl)
  have blocks := clone_vec ssa.SsaBlock.Insts.CoreCloneClone clone_block
  cases f
  simp [ssa.SsaFunction.Insts.CoreCloneClone.clone, ssa.FuncId.Insts.CoreCloneClone.clone,
    ssa.CallConv.Insts.CoreCloneClone.clone, core.clone.impls.CloneU32.clone,
    core.clone.impls.CloneU16.clone, types, blocks, lift, bind_ok]

private abbrev Blocks := alloc.vec.Vec ssa.SsaBlock

private theorem read_row (rows : Blocks) (i : Usize) (row : ssa.SsaBlock)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) rows i = ok row) :
    rows.val[i.val]? = some row := by
  obtain ⟨inside, selected⟩ := vidx_ok _ _ _ read
  simp only [List.getElem?_eq_getElem inside, selected]

private theorem set_row (rows : Blocks) (i : Usize) (row : ssa.SsaBlock)
    (inside : i.val < rows.val.length) :
    (rows.set i row).val[i.val]? = some row := by
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]

private theorem set_other (rows : Blocks) (i : Usize) (row : ssa.SsaBlock)
    (j : Nat) (different : i.val ≠ j) :
    (rows.set i row).val[j]? = rows.val[j]? := by
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne different]

/-- The production append loop replaces only the predecessor row and
appends the successor's instructions in source order. -/
theorem append_body {rows movedRows : Blocks} {moved : alloc.vec.Vec ssa.SsaInstr}
    {a : Usize} {original : ssa.SsaBlock}
    (row : rows.val[a.val]? = some original)
    (run : opt.rewrite.merge_blocks_loop0_loop0_loop1 rows a moved 0#usize = ok movedRows) :
    (∃ result, movedRows.val[a.val]? = some result ∧
      result = { original with instrs := result.instrs } ∧
      result.instrs.val = original.instrs.val ++ moved.val) ∧
      (∀ j, a.val ≠ j → movedRows.val[j]? = rows.val[j]?) := by
  let atRow (current : Blocks) (visited : List ssa.SsaInstr) : Prop :=
    (∃ result, current.val[a.val]? = some result ∧
      result = { original with instrs := result.instrs } ∧
      result.instrs.val = original.instrs.val ++ visited) ∧
      (∀ j, a.val ≠ j → current.val[j]? = rows.val[j]?)
  unfold opt.rewrite.merge_blocks_loop0_loop0_loop1 at run
  refine loop_partial _ (fun (current, cursor) => cursor.val ≤ moved.val.length ∧
      atRow current (moved.val.take cursor.val)) (fun result => atRow result moved.val)
    ?_ _ ⟨by simp, ⟨original, row, rfl, by simp⟩, by simp⟩ _ run
  rintro ⟨current, cursor⟩ ⟨bounded, ⟨previous, atPrevious, previousRow, previousCode⟩, other⟩
  constructor
  · intro final stopped
    simp only [opt.rewrite.merge_blocks_loop0_loop0_loop1.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i last
      have atEnd : cursor.val = moved.val.length := by
        change ¬ cursor.val < moved.val.length at last
        omega
      cases Result.ok_injective stopped
      exact ⟨⟨previous, atPrevious, previousRow, by rwa [atEnd, List.take_length] at previousCode⟩,
        other⟩
  · intro next advance
    simp only [opt.rewrite.merge_blocks_loop0_loop0_loop1.body] at advance
    split at advance
    · obtain ⟨⟨block, edit⟩, opened, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨inside, selected, rfl⟩ := vidx_mut_ok _ _ _ _ opened
      have same : block = previous := Option.some.inj
        ((show current.val[a.val]? = some block by simp [List.getElem?_eq_getElem inside, selected]).symm.trans atPrevious)
      rw [same] at advance
      obtain ⟨instr, indexed, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨within, rfl⟩ := vidx_ok _ _ _ indexed
      rw [clone_instr, bind_ok] at advance
      obtain ⟨code, pushed, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨following, incremented, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      refine ⟨by have index := add1_ok _ _ incremented; omega,
        ⟨{ previous with instrs := code }, set_row _ _ _ inside, ?_, ?_⟩, ?_⟩
      · exact congrArg (fun b : ssa.SsaBlock => { b with instrs := code }) previousRow
      · rw [push_ok _ _ _ pushed, previousCode, add1_ok _ _ incremented,
          List.take_succ_eq_append_getElem within, List.append_assoc]
      · intro j different
        rw [set_other _ _ _ _ different, other j different]
    · cases Result.ok_injective advance

/-- One production join retains the predecessor identity, moves the
successor's code and terminator, and leaves an empty unreachable row at
the successor index. The argument assignments are made before either row
is changed. -/
structure Join (before after : Blocks) (a : Usize) (oldTable newTable : alloc.vec.Vec ssa.ValId) where
  b : Usize
  predecessor : ssa.SsaBlock
  successor : ssa.SsaBlock
  result : ssa.SsaBlock
  args : alloc.vec.Vec ssa.ValId
  distinct : a.val ≠ b.val
  indexVal : (UScalar.cast .U32 b).val = b.val
  beforePred : before.val[a.val]? = some predecessor
  beforeSucc : before.val[b.val]? = some successor
  jump : predecessor.term = .Jump (UScalar.cast .U32 b) args
  binding : opt.rewrite.merge_blocks_loop0_loop0_loop0 oldTable args successor.params 0#usize = ok newTable
  afterPred : after.val[a.val]? = some result
  afterSucc : after.val[b.val]? = some
    { successor with params := alloc.vec.Vec.new _, instrs := alloc.vec.Vec.new _, term := .Unreachable }
  id : result.id = predecessor.id
  params : result.params = predecessor.params
  instructions : result.instrs.val = predecessor.instrs.val ++ successor.instrs.val
  terminator : result.term = successor.term
  other : ∀ (j : Nat), a.val ≠ j → b.val ≠ j → after.val[j]? = before.val[j]?

private theorem based_on_read {rows : Blocks} {i : Usize} {block : ssa.SsaBlock}
    {write : ssa.SsaBlock → Blocks}
    (opened : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) rows i = ok (block, write)) :
    rows.val[i.val]? = some block ∧ write = rows.set i ∧ i.val < rows.val.length := by
  obtain ⟨inside, same, write⟩ := vidx_mut_ok _ _ _ _ opened
  exact ⟨by simp [List.getElem?_eq_getElem inside, same], write, inside⟩

/-- A continuing merge loop that requests another join has committed one
actual splice and one actual production substitution-table update. -/
theorem join_step {n a guard nextGuard : Usize} {preds : alloc.vec.Vec U32}
    {before after : Blocks} {count countAfter : U32} {oldTable newTable : alloc.vec.Vec ssa.ValId}
    {again : Bool}
    (run : opt.rewrite.merge_blocks_loop0_loop0.body n preds a before count oldTable again guard =
      ok (cont (after, countAfter, newTable, true, nextGuard))) :
    ∃ joined : Join before after a oldTable newTable,
      joined.b ≠ 0#usize ∧ preds.val[joined.b.val]? = some 1#u32 ∧
      count + 1#u32 = ok countAfter := by
  simp only [opt.rewrite.merge_blocks_loop0_loop0.body] at run
  split at run
  · split at run
    · obtain ⟨guardIndex, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨predecessor, readPredecessor, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [clone_term, bind_ok] at run
      split at run <;> try { cases Result.ok_injective run }
      next destination args terminal =>
        let b := UScalar.cast .Usize destination
        simp only [lift, bind_ok] at run
        change (if b != 0#usize then _ else _) = _ at run
        split at run
        · rename_i notEntry
          split at run
          · rename_i notSelf
            obtain ⟨countIn, readCount, run⟩ := (bind_eq_ok _ _ _).mp run
            split at run
            · rename_i single
              obtain ⟨successor, readSuccessor, run⟩ := (bind_eq_ok _ _ _).mp run
              rw [clone_vals, bind_ok] at run
              obtain ⟨replaced, bindArgs, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨⟨replaceFrom, writeFrom⟩, openFrom, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨fromAt, putFrom, fromInside⟩ := based_on_read openFrom
              have fromRow := read_row before b successor readSuccessor
              have fromEq : replaceFrom = successor := Option.some.inj (fromAt.symm.trans fromRow)
              rw [fromEq, putFrom] at run
              simp only [core.mem.replace] at run
              let cleared := { successor with instrs := alloc.vec.Vec.new ssa.SsaInstr }
              let v := before.set b cleared
              change Std.bind
                (opt.rewrite.merge_blocks_loop0_loop0_loop1 v a successor.instrs 0#usize) _ = _ at run
              obtain ⟨moved, append, run⟩ := (bind_eq_ok _ _ _).mp run
              have distinct : a.val ≠ b.val := by
                intro same
                have equal : b = a := UScalar.eq_of_val_eq same.symm
                have check : (b != a) = true := notSelf
                rw [equal] at check
                simp at check
              have predecessorAt := read_row before a predecessor readPredecessor
              have unchanged : v.val[a.val]? = some predecessor :=
                (set_other before b cleared a.val (Ne.symm distinct)).trans predecessorAt
              obtain ⟨⟨joined, joinedAt, joinedRow, joinedCode⟩, rest⟩ := append_body unchanged append
              have clearedAt : moved.val[b.val]? = some cleared :=
                (rest b.val distinct).trans (set_row before b cleared fromInside)
              obtain ⟨⟨beforeTerm, writeTerm⟩, openTerm, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨termAt, putTerm, termInside⟩ := based_on_read openTerm
              have termEq : beforeTerm = cleared := Option.some.inj (termAt.symm.trans clearedAt)
              rw [termEq, putTerm] at run
              let unreachable := { cleared with term := ssa.SsaTerm.Unreachable }
              let v1 := moved.set b unreachable
              change Std.bind
                (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) v1 b) _ = _ at run
              obtain ⟨⟨beforeParams, writeParams⟩, openParams, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨paramsAt, putParams, paramsInside⟩ := based_on_read openParams
              have paramsEq : beforeParams = unreachable := Option.some.inj
                (paramsAt.symm.trans (set_row moved b unreachable termInside))
              rw [paramsEq, putParams] at run
              let empty := { unreachable with params := alloc.vec.Vec.new ssa.ValId }
              let v2 := v1.set b empty
              change Std.bind
                (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) v2 a) _ = _ at run
              obtain ⟨⟨beforeJoin, writeJoin⟩, openJoin, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨joinAt, putJoin, joinInside⟩ := based_on_read openJoin
              have retained : v2.val[a.val]? = some joined := by
                rw [set_other v1 b empty a.val (Ne.symm distinct),
                  set_other moved b unreachable a.val (Ne.symm distinct), joinedAt]
              have joinEq : beforeJoin = joined := Option.some.inj (joinAt.symm.trans retained)
              rw [joinEq, putJoin] at run
              obtain ⟨increment, incremented, run⟩ := (bind_eq_ok _ _ _).mp run
              have castBack : UScalar.cast .U32 b = destination :=
                UScalar.eq_of_val_eq (by simp [b])
              have readPred : preds.val[b.val]? = some 1#u32 := by
                obtain ⟨inBounds, read⟩ := vidx_ok _ _ _ readCount
                rw [List.getElem?_eq_getElem inBounds, ← read, single]
              cases Result.ok_injective run
              let out := { joined with term := successor.term }
              have joinedId := congrArg ssa.SsaBlock.id joinedRow
              have joinedParams := congrArg ssa.SsaBlock.params joinedRow
              refine ⟨⟨b, predecessor, successor, out, args, distinct, by rw [castBack]; simp [b], predecessorAt, fromRow,
                  by simpa only [castBack] using terminal, bindArgs, set_row _ _ _ joinInside,
                  ?_, joinedId, joinedParams,
                  joinedCode, rfl, ?_⟩, ?_, readPred, incremented⟩
              · rw [set_other v2 a out b.val distinct, set_row v1 b empty paramsInside]
              · intro j notA notB
                rw [set_other v2 a out j notA, set_other v1 b empty j notB,
                  set_other moved b unreachable j notB, rest j notA, set_other before b cleared j notB]
              · intro atEntry
                change b = 0#usize at atEntry
                have check : (b != 0#usize) = true := notEntry
                rw [atEntry] at check
                simp at check
            · cases Result.ok_injective run
          · cases Result.ok_injective run
        · cases Result.ok_injective run
    · cases Result.ok_injective run
  · cases Result.ok_injective run

/-- The moved instruction at each successor index now follows the
predecessor's instruction prefix. -/
theorem Join.moved_instruction {before after : Blocks} {a : Usize}
    {oldTable newTable : alloc.vec.Vec ssa.ValId} (join : Join before after a oldTable newTable) (i : Nat) :
    join.result.instrs.val[join.predecessor.instrs.val.length + i]? = join.successor.instrs.val[i]? := by
  rw [join.instructions, List.getElem?_append_right (by omega)]
  simp

open Spec FullMachine FullSsa FullPassSound
open ProgramSimulation InstDceFull

/-- The original boundary jump computes all argument reads before any
parameter write. A disappearing backward edge still charges once on the
source side, with precisely the scheduler trace from the FullSsa machine. -/
theorem Join.original_jump {before after : Blocks} {a : Usize}
    {oldTable newTable : alloc.vec.Vec ssa.ValId} (join : Join before after a oldTable newTable)
    {f : ssa.SsaFunction} (rows : f.blocks = before)
    (runtime : Runtime World) (program : Program) (s : State World) (base : Nat)
    (entry : List ssa.ValId) (localEntry : ssa.FuncId → Option Nat)
    (pc : s.frame.point.pc = CoreToFullSsa.blockPc f base a.val + join.predecessor.instrs.val.length)
    (arity : join.successor.params.val.length = join.args.val.length)
    (placed : CoreToFullSsa.codeAt program s =
      (CoreToFullSsa.term f base entry localEntry join.predecessor.term).map FullSsa.Block.control)
    {values : List (Nat × FullVal)}
    (read : readArguments s.frame.regs ((join.successor.params.val.zip join.args.val).map
      (fun (dst, arg) => (CoreToFullSsa.slot entry dst, CoreToFullSsa.operand entry arg))) = some values) :
    let next := s.withRegs (writeArguments s.frame.regs values)
    let charged := if join.b.val ≤ a.val then next.charge runtime 1 else ([], next)
    step runtime program s =
      .next charged.1 (charged.2.atPc (CoreToFullSsa.blockPc f base join.b.val)) ∧
    eraseInternalEvents charged.1 = [] := by
  have cast := join.indexVal
  have sourceRow : f.blocks.val[a.val]? = some join.predecessor := by rw [rows]; exact join.beforePred
  have targetRow : f.blocks.val[join.b.val]? = some join.successor := by rw [rows]; exact join.beforeSucc
  let edge : Edge := ⟨CoreToFullSsa.blockPc f base join.b.val, (join.successor.params.val.zip join.args.val).map
    (fun (dst, arg) => (CoreToFullSsa.slot entry dst, CoreToFullSsa.operand entry arg))⟩
  have code : CoreToFullSsa.codeAt program s = some (.control (.condBr (.constant (.bool true)) edge edge)) := by
    rw [placed, join.jump]
    simp [CoreToFullSsa.term, CoreToFullSsa.edge, cast, targetRow, arity, edge]
  have stepped : step runtime program s = FullMachine.jump runtime
      (s.withRegs (writeArguments s.frame.regs values)) edge.target := by
    change (match CoreToFullSsa.codeAt program s with
      | none => TracedStep.stuck
      | some statement => exec runtime program s statement) = _
    simp only [code, exec, execTerm, Operand.read, ↓reduceIte]
    change (match readArguments s.frame.regs edge.arguments with
      | none => TracedStep.stuck
      | some found => FullMachine.jump runtime (s.withRegs (writeArguments s.frame.regs found)) edge.target) = _
    rw [read]
  have direction : edge.target ≤ s.frame.point.pc ↔ join.b.val ≤ a.val := by
    change CoreToFullSsa.blockPc f base join.b.val ≤ s.frame.point.pc ↔ _
    rw [pc]
    exact LiftLayout.edge_before_terminator_iff f base sourceRow (List.getElem?_eq_some_iff.mp targetRow).1
  rw [stepped]
  by_cases backward : join.b.val ≤ a.val
  · have edgeBackward := direction.mpr backward
    simp only [FullMachine.jump, State.withRegs, edgeBackward, backward, ↓reduceIte]
    unfold State.charge
    constructor
    · rfl
    · dsimp only
      unfold Spec.charge
      split <;> simp [Spec.yieldTrace, eraseInternalEvents]
  · have edgeForward : ¬edge.target ≤ s.frame.point.pc := fun h => backward (direction.mp h)
    simp [FullMachine.jump, State.withRegs, edgeForward, backward, edge, eraseInternalEvents]

private abbrev JoinStep := ControlFlow (Blocks × U32 × alloc.vec.Vec ssa.ValId × Bool × Usize)
  (Blocks × U32 × alloc.vec.Vec ssa.ValId)

private theorem finished_row {n a guard : Usize} {preds : alloc.vec.Vec U32}
    {blocks out : Blocks} {count resultCount : U32} {table resultTable : alloc.vec.Vec ssa.ValId}
    {again : Bool}
    (run : opt.rewrite.merge_blocks_loop0_loop0.body n preds a blocks count table again guard =
      ok (done (out, resultCount, resultTable))) :
    (out, resultCount, resultTable) = (blocks, count, table) := by
  simp only [opt.rewrite.merge_blocks_loop0_loop0.body] at run
  split at run
  · split at run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨block, _, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [clone_term, bind_ok] at run
      split at run <;> try { cases Result.ok_injective run }
      next _ _ _ =>
        simp only [lift, bind_ok] at run
        split at run
        · split at run
          · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            split at run
            · simp [bind_eq_ok, core.mem.replace] at run
            · cases Result.ok_injective run
          · cases Result.ok_injective run
        · cases Result.ok_injective run
    · exact (ControlFlow.done.inj (Result.ok_injective run)).symm
  · exact (ControlFlow.done.inj (Result.ok_injective run)).symm

private theorem stopped_join {n a guard next : Usize} {preds : alloc.vec.Vec U32}
    {blocks out : Blocks} {count resultCount : U32} {table resultTable : alloc.vec.Vec ssa.ValId}
    {again : Bool}
    (run : opt.rewrite.merge_blocks_loop0_loop0.body n preds a blocks count table again guard =
      ok (cont (out, resultCount, resultTable, false, next))) :
    (out, resultCount, resultTable) = (blocks, count, table) := by
  have unchanged {cursor : Usize}
      (run : (ok (cont (blocks, count, table, false, cursor)) : Result JoinStep) =
        ok (cont (out, resultCount, resultTable, false, next))) :
      (out, resultCount, resultTable) = (blocks, count, table) := by
    cases Result.ok_injective run
    rfl
  simp only [opt.rewrite.merge_blocks_loop0_loop0.body] at run
  split at run
  · split at run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨block, _, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [clone_term, bind_ok] at run
      split at run <;> try exact unchanged run
      next _ _ _ =>
        simp only [lift, bind_ok] at run
        split at run
        · split at run
          · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            split at run
            · simp [bind_eq_ok, core.mem.replace] at run
            · exact unchanged run
          · exact unchanged run
        · exact unchanged run
    · cases Result.ok_injective run
  · cases Result.ok_injective run

private abbrev Plan := Blocks × U32 × alloc.vec.Vec ssa.ValId

/-- A history records the real splices in order, using the incoming
counts produced at the start of the scan. -/
inductive History (preds : alloc.vec.Vec U32) : Plan → Plan → Prop where
  | refl (start : Plan) : History preds start start
  | join {start : Plan} {before after : Blocks} {count countAfter : U32}
      {oldTable newTable : alloc.vec.Vec ssa.ValId} {a : Usize}
      (past : History preds start (before, count, oldTable))
      (edit : Join before after a oldTable newTable)
      (nonEntry : edit.b ≠ 0#usize)
      (oneIncoming : preds.val[edit.b.val]? = some 1#u32)
      (increment : count + 1#u32 = ok countAfter) :
      History preds start (after, countAfter, newTable)

private theorem history_row {preds : alloc.vec.Vec U32} {n a : Usize}
    {start : Plan} {blocks out : Blocks} {count resultCount : U32}
    {table resultTable : alloc.vec.Vec ssa.ValId}
    (past : History preds start (blocks, count, table))
    (run : opt.rewrite.merge_blocks_loop0_loop0 blocks n preds count table a true 0#usize =
      ok (out, resultCount, resultTable)) :
    History preds start (out, resultCount, resultTable) := by
  unfold opt.rewrite.merge_blocks_loop0_loop0 at run
  refine loop_partial _ (fun (rows, count, table, _, _) => History preds start (rows, count, table))
    (History preds start) ?_ _ past _ run
  rintro ⟨rows, count, table, again, guard⟩ prior
  constructor
  · intro out finished
    obtain ⟨rows', resultCount, resultTable⟩ := out
    rw [finished_row finished]
    exact prior
  · rintro ⟨rows', resultCount, resultTable, nextAgain, cursor⟩ advancing
    cases nextAgain
    · change History preds start (rows', resultCount, resultTable)
      rw [stopped_join advancing]
      exact prior
    · obtain ⟨edit, nonEntry, oneIncoming, increment⟩ := join_step advancing
      exact prior.join edit nonEntry oneIncoming increment

theorem history_scan {preds : alloc.vec.Vec U32} {n : Usize}
    {blocks out : Blocks} {count resultCount : U32} {table resultTable : alloc.vec.Vec ssa.ValId}
    (run : opt.rewrite.merge_blocks_loop0 blocks n preds count table 0#usize =
      ok (out, resultCount, resultTable)) :
    History preds (blocks, count, table) (out, resultCount, resultTable) := by
  unfold opt.rewrite.merge_blocks_loop0 at run
  refine loop_partial _ (fun (rows, count', table', _) =>
      History preds (blocks, count, table) (rows, count', table'))
    (History preds (blocks, count, table)) ?_ _ (.refl _) _ run
  rintro ⟨rows, count', table', cursor⟩ past
  constructor
  · intro result stopped
    simp only [opt.rewrite.merge_blocks_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact past
  · intro next advance
    simp only [opt.rewrite.merge_blocks_loop0.body] at advance
    split at advance
    · obtain ⟨⟨rows', afterCount, afterTable⟩, scans, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      exact history_row past scans
    · cases Result.ok_injective advance

structure Output (input output : ssa.SsaFunction) (count : U32) where
  preds : alloc.vec.Vec U32
  initial : alloc.vec.Vec ssa.ValId
  rows : Blocks
  table : alloc.vec.Vec ssa.ValId
  predCounts : opt.rewrite.pred_counts input = ok preds
  identity : opt.rewrite.identity_subst input.val_types.len = ok initial
  history : History preds (input.blocks, 0#u32, initial) (rows, count, table)
  finish : (0#u32 < count ∧ ∃ resolved,
    opt.rewrite.apply_subst { input with blocks := rows } table.slice = ok (output, resolved)) ∨
    (¬0#u32 < count ∧ output = { input with blocks := rows })

/-- The production entry runs the recorded joins and then applies their
shared substitution table. -/
theorem production_output {input output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.merge_blocks input = ok (count, output)) : Nonempty (Output input output count) := by
  simp only [opt.rewrite.merge_blocks] at run
  obtain ⟨preds, counted, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨initial, identity, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨blocks, merged, table⟩, scan, run⟩ := (bind_eq_ok _ _ _).mp run
  have history := history_scan scan
  change (if 0#u32 < merged then _ else _) = _ at run
  split at run
  · rename_i edited
    simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at run
    obtain ⟨⟨target, resolved⟩, substRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    exact ⟨⟨preds, initial, blocks, table, counted, identity, history, .inl ⟨edited, resolved, substRun⟩⟩⟩
  · rename_i untouched
    cases Result.ok_injective run
    exact ⟨⟨preds, initial, blocks, table, counted, identity, history, .inr ⟨untouched, rfl⟩⟩⟩

private theorem prepend_hidden {next : State World → TracedStep (State World)}
    {related : State World → State World → Prop} {s t : State World} {tr : Trace}
    {target : TracedStep (State World)}
    (taken : next s = .next tr t) (hidden : eraseInternalEvents tr = []) (matchRest : MatchStep next related t target) :
    MatchStep next related s target := by
  cases target with
  | stuck => trivial
  | next =>
    obtain ⟨events, finish, path, observed, agrees⟩ := matchRest
    exact ⟨tr ++ events, finish, Steps.next taken path,
      by simp only [eraseInternalEvents_append, hidden, List.nil_append, observed], agrees⟩
  | done =>
    obtain ⟨events, last, finish, path, done, observed⟩ := matchRest
    exact ⟨tr ++ events, last, finish, Steps.next taken path, done,
      by rw [List.append_assoc, eraseInternalEvents_append, hidden, List.nil_append, observed]⟩
  | blocked =>
    obtain ⟨events, last, finish, suspended, path, blocked, observed, agrees⟩ := matchRest
    exact ⟨tr ++ events, last, finish, suspended, Steps.next taken path, blocked,
      by rw [List.append_assoc, eraseInternalEvents_append, hidden, List.nil_append, observed], agrees⟩

/-- An eliminated boundary is tied to a splice in the production plan and
to the original FullSsa projection of its predecessor terminator. -/
structure RemovedEdge {input output : ssa.SsaFunction} {count : U32}
    (plan : Output input output count) (program : Program) (state : State World) where
  before : Blocks
  after : Blocks
  oldTable : alloc.vec.Vec ssa.ValId
  newTable : alloc.vec.Vec ssa.ValId
  oldCount : U32
  newCount : U32
  a : Usize
  edit : Join before after a oldTable newTable
  prefixPlan : History plan.preds (input.blocks, 0#u32, plan.initial) (before, oldCount, oldTable)
  suffixPlan : History plan.preds (after, newCount, newTable) (plan.rows, count, plan.table)
  nonEntry : edit.b ≠ 0#usize
  oneIncoming : plan.preds.val[edit.b.val]? = some 1#u32
  increment : oldCount + 1#u32 = ok newCount
  f : ssa.SsaFunction
  rows : f.blocks = before
  base : Nat
  entry : List ssa.ValId
  localEntry : ssa.FuncId → Option Nat
  point : state.frame.point.pc = CoreToFullSsa.blockPc f base a.val + edit.predecessor.instrs.val.length
  arity : edit.successor.params.val.length = edit.args.val.length
  code : CoreToFullSsa.codeAt program state =
    (CoreToFullSsa.term f base entry localEntry edit.predecessor.term).map FullSsa.Block.control
  values : List (Nat × FullVal)
  read : readArguments state.frame.regs ((edit.successor.params.val.zip edit.args.val).map
    (fun (dst, arg) => (CoreToFullSsa.slot entry dst, CoreToFullSsa.operand entry arg))) = some values

def RemovedEdge.transfer {input output : ssa.SsaFunction} {count : U32}
    {plan : Output input output count} {program : Program} {state : State World}
    (edge : RemovedEdge plan program state) (runtime : Runtime World) : Trace × State World :=
  let written := state.withRegs (writeArguments state.frame.regs edge.values)
  let charged := if edge.edit.b.val ≤ edge.a.val then written.charge runtime 1 else ([], written)
  (charged.1, charged.2.atPc (CoreToFullSsa.blockPc edge.f edge.base edge.edit.b.val))

inductive Site (runtime : Runtime World) (before after : Program) (layout : Relocation)
    {input output : ssa.SsaFunction} {count : U32} (plan : Output input output count) :
    State World → State World → Prop where
  | unchanged {s t} : ProgramSimulation.Site runtime before after layout s t → Site runtime before after layout plan s t
  | merged {s t} (edge : RemovedEdge plan before s)
      (reached : Site runtime before after layout plan (edge.transfer runtime).2 t)
      (related : StateAgreement layout (edge.transfer runtime).2 t) :
      Site runtime before after layout plan s t

theorem Site.match {runtime : Runtime World} {before after : Program} {layout : Relocation}
    {input output : ssa.SsaFunction} {count : U32} {plan : Output input output count} {s t : State World}
    (site : Site runtime before after layout plan s t) (related : StateAgreement layout s t) :
    MatchStep (step runtime before) (StateAgreement layout) s (step runtime after t) := by
  induction site with
  | unchanged site => exact site.match_step related
  | merged edge _ relatedAtEdge ih =>
    obtain ⟨executed, hidden⟩ := edge.edit.original_jump edge.rows runtime before _
      edge.base edge.entry edge.localEntry edge.point edge.arity edge.code edge.read
    exact prepend_hidden executed hidden (ih relatedAtEdge)

/-- Complete the simulation at linked sites of the production history.
The site relation can consume removed source edges using their exact
local trace before matching the next target instruction. -/
theorem semantic_refinement (runtime : Runtime World) {input output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.merge_blocks input = ok (count, output))
    (source target : Program) (layout : Relocation) (s₀ t₀ : State World)
    (start : StateAgreement layout s₀ t₀)
    (cover : ∀ (outputRows : Output input output count) s t,
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
      StateAgreement layout s t → Site runtime source target layout outputRows s t) :
    ObservableTraceRefines (executionTraces runtime target t₀) (executionTraces runtime source s₀) ∧
    ∀ (fuel : Nat) (trace : Trace) (final : Final),
      TracedStep.run (step runtime target) fuel t₀ = (trace, some (.inl final)) →
      ∃ sourceFuel events, TracedStep.run (step runtime source) sourceFuel s₀ =
        (events, some (.inl final)) ∧ eraseInternalEvents events = eraseInternalEvents trace := by
  obtain ⟨rows⟩ := production_output run
  have matched (s t) (paired : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
      (related : StateAgreement layout s t) :=
    (cover rows s t paired related).match related
  exact ⟨observable_trace_refines_paired runtime source target (StateAgreement layout) s₀ t₀ start matched,
    fun _ _ _ finished => NativeTco.matched_final_run matched ⟨[], [], .refl _, .refl _, rfl⟩ start finished⟩

end BeamcProofs.Opt.Extracted.MergeBlocks
