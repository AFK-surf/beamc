import BeamcProofs.Opt.Extracted.Licm
import BeamcProofs.Opt.FactsSound
import BeamcProofs.Opt.FullPassSound.Motion

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Ssa (add1_ok bind_eq_ok loop_ind push_ok vidx_ok)

private theorem checked_small_integer_range {lo hi : Std.I64}
    (checked : opt.facts.well_formed (.SmallInt lo hi) = ok true) :
    fixMin ≤ lo.val ∧ hi.val ≤ fixMax := by
  simp only [opt.facts.well_formed] at checked
  split at checked
  · rw [bind_eq_ok] at checked
    obtain ⟨minimum, minimumRead, checked⟩ := checked
    split at checked
    · rename_i aboveMinimum
      rw [bind_eq_ok] at checked
      obtain ⟨maximum, maximumRead, checked⟩ := checked
      have belowMaximum : hi ≤ maximum := of_decide_eq_true (Result.ok_injective checked)
      have minBound := FactsProofs.fix_min_spec
      have maxBound := FactsProofs.fix_max_spec
      rw [minimumRead, WP.spec_ok] at minBound
      rw [maximumRead, WP.spec_ok] at maxBound
      have above : minimum.val ≤ lo.val := by scalar_tac
      have below : hi.val ≤ maximum.val := by scalar_tac
      exact ⟨by simpa only [fixMin, minBound] using above, by simpa only [fixMax, maxBound] using below⟩
    · simp at checked
  · simp at checked

/-- The production LICM predicate permits boxing only after reading a
small-integer fact. A checked fact realized by the raw input proves
that the value being boxed lies in the native fixnum range. -/
theorem production_fixed_box {core : ssa.SsaProgram} {fi : Std.Usize} {facts : opt.facts.Facts}
    {dst src : ssa.ValId}
    (candidate : opt.licm.speculatable core fi facts (.BoxI64 dst src) = ok true)
    (value : Int64)
    (valid : ∀ lo hi, opt.facts.Facts.val facts fi src = ok (.SmallInt lo hi) →
      opt.facts.well_formed (.SmallInt lo hi) = ok true ∧ lo.val ≤ value.toInt ∧ value.toInt ≤ hi.val) :
    (fixMin ≤ value.toInt ∧ value.toInt ≤ fixMax) ∧
      ∀ (runtime : Runtime World) (caller : Nat) (process : Process World),
        Prim.eval runtime caller process .boxI64 [.i64 value] = .values [.int value.toInt] process [] := by
  rw [opt.licm.speculatable, bind_eq_ok] at candidate
  obtain ⟨_, _, candidate⟩ := candidate
  change Std.bind (opt.facts.Facts.val facts fi src) _ = _ at candidate
  rw [bind_eq_ok] at candidate
  obtain ⟨fact, factRead, candidate⟩ := candidate
  cases fact <;> simp [FactsProofs.int_range_eq] at candidate
  case SmallInt lo hi =>
    obtain ⟨formed, above, below⟩ := valid lo hi factRead
    obtain ⟨minimum, maximum⟩ := checked_small_integer_range formed
    exact ⟨⟨minimum.trans above, below.trans maximum⟩, fun _ _ _ => rfl⟩

private def uncheckedArithmetic (dst lhs rhs : ssa.ValId) : I64Op → ssa.SsaInstr
  | .add => .Add dst lhs rhs none
  | .sub => .Sub dst lhs rhs none
  | .mul => .Mul dst lhs rhs none

private def arithmeticCode : I64Op → Std.U8
  | .add => 0#u8
  | .sub => 1#u8
  | .mul => 2#u8

/-- The unchecked arithmetic allowed by LICM has an I64 destination.
An accepted arithmetic fact makes the represented operation succeed
silently on the same raw inputs before or after a loop edge. -/
theorem production_small_arithmetic {program : ssa.SsaProgram} {fi : Std.Usize} {facts : opt.facts.Facts}
    {dst lhs rhs : ssa.ValId} (op : I64Op)
    (candidate : opt.licm.speculatable program fi facts (uncheckedArithmetic dst lhs rhs op) = ok true)
    (left right : Int64) {leftFact rightFact resultFact : witness.ValFact}
    (certified : opt.facts.arith_proven_small (arithmeticCode op) leftFact rightFact = ok (some resultFact))
    (leftValid : FactsProofs.gamma leftFact (.int left.toInt))
    (rightValid : FactsProofs.gamma rightFact (.int right.toInt)) :
    (∃ function : ssa.SsaFunction,
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) program.functions fi =
        ok function ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValType)
        function.val_types (UScalar.cast .Usize dst) = ok .I64) ∧
      ∀ (runtime : Runtime World) (caller : Nat) (process : Process World),
        Prim.eval runtime caller process (.checkedI64 op) [.i64 left, .i64 right] =
          .values [.i64 (Int64.ofInt (op.eval left.toInt right.toInt))] process [] := by
  constructor
  · cases op <;>
      simp only [uncheckedArithmetic, opt.licm.speculatable, lift, bind_ok, bind_eq_ok] at candidate
    all_goals
      obtain ⟨function, found, rep, repRead, candidate⟩ := candidate
      cases rep <;> simp at candidate
      exact ⟨function, found, repRead⟩
  · intro runtime caller process
    have sound := FactsProofs.arith_proven_small_sound (arithmeticCode op) leftFact rightFact
    rw [certified, WP.spec_ok] at sound
    obtain ⟨lo, hi, _, minBound, _, maxBound, bounds⟩ := sound resultFact rfl
    have same : FactsProofs.opInt (arithmeticCode op) left.toInt right.toInt =
        op.eval left.toInt right.toInt := by
      cases op <;> simp [FactsProofs.opInt, arithmeticCode, I64Op.eval]
    obtain ⟨lower, upper⟩ := bounds left.toInt right.toInt leftValid rightValid
    rw [same] at lower upper
    let value := op.eval left.toInt right.toInt
    have fits : Int64.minValue.toInt ≤ value ∧ value ≤ Int64.maxValue.toInt := by
      rw [Int64.toInt_minValue, Int64.toInt_maxValue]
      change lo.val ≤ value at lower
      change value ≤ hi.val at upper
      omega
    change (if Int64.minValue.toInt ≤ value ∧ value ≤ Int64.maxValue.toInt
      then PrimOutcome.values [.i64 (Int64.ofInt value)] process []
      else .failed ⟨.error, .atom atomBadarith, .nil⟩ process []) = _
    rw [ite_eq_left fits]

/-- The real LICM speculation check admits a tuple projection only
with an in-range tuple fact. A tuple satisfying that fact produces a
value silently in any process, including in the loop preheader. -/
theorem production_tuple_projection {core : ssa.SsaProgram} {fi : Std.Usize} {facts : opt.facts.Facts}
    {dst tuple : ssa.ValId} {index : Std.U32}
    (candidate : opt.licm.speculatable core fi facts (.TupleGet dst tuple index) = ok true)
    (fields : List FullVal)
    (realizesFact : ∀ arity, opt.facts.Facts.val facts fi tuple = ok (.Tuple arity) →
      fields.length = arity.val) :
    ∃ field, fields[index.val]? = some field ∧
      ∀ (runtime : Runtime World) (caller : Nat) (process : Process World),
        Prim.eval runtime caller process (.tupleGet index.val) [.tuple fields] =
          .values [field] process [] := by
  obtain ⟨arity, fact, within⟩ := Extracted.Licm.speculated_tuple_index candidate
  have bound : index.val < fields.length := by
    rw [realizesFact arity fact]
    exact within
  refine ⟨fields[index.val], List.getElem?_eq_getElem bound, ?_⟩
  intro runtime caller process
  simp [Prim.eval, List.getElem?_eq_getElem bound]

theorem production_tuple_projection_across_edge
    {core : ssa.SsaProgram} {fi : Std.Usize} {facts : opt.facts.Facts}
    {dst tuple : ssa.ValId} {index : Std.U32}
    (candidate : opt.licm.speculatable core fi facts (.TupleGet dst tuple index) = ok true)
    (runtime : Runtime World) (state : State World) (edge : Edge) (operand : Operand)
    (fields : List FullVal)
    (realizesFact : ∀ arity, opt.facts.Facts.val facts fi tuple = ok (.Tuple arity) →
      fields.length = arity.val)
    (reads : ([operand] : List Operand).mapM (Operand.read state.frame.regs) = some [.tuple fields])
    (keepsInput : ∀ slot ∈ ([operand] : List Operand).flatMap operandSlots,
      slot ∉ edge.arguments.map Prod.fst)
    (takes : execEdge runtime state edge = .next trace after) :
    ∃ field, fields[index.val]? = some field ∧
      ([operand] : List Operand).mapM (Operand.read after.frame.regs) = some [.tuple fields] ∧
      Prim.eval runtime after.currentModule after.process (.tupleGet index.val) [.tuple fields] =
        .values [field] after.process [] := by
  obtain ⟨field, lookup, evaluates⟩ := production_tuple_projection (World := World)
    candidate fields realizesFact
  exact ⟨field, lookup, replay_pure_after_edge runtime state edge (.tupleGet index.val) [operand]
    reads (evaluates runtime state.currentModule) keepsInput takes⟩

/-- The real candidate collector appends the current instruction only
after both speculation and loop-invariant operand checks pass. -/
theorem production_appended_candidate {program : ssa.SsaProgram} {fi : Std.Usize}
    {facts : opt.facts.Facts} {loopBody moved nextMoved : opt.util.BitSet}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {function : ssa.SsaFunction}
    {blockIndex instrIndex nextIndex : Std.Usize}
    {candidates nextCandidates : alloc.vec.Vec (Std.U32 × Std.U32)}
    (scan : opt.licm.licm_loop0_loop1_loop0.body program.atom_table program.functions
      program.exports program.literals program.on_load program.records fi facts loopBody defs
      blockIndex function moved candidates instrIndex = ok (.cont (nextMoved, nextCandidates, nextIndex)))
    (appended : nextCandidates ≠ candidates) :
    ∃ (block : ssa.SsaBlock) (instruction : ssa.SsaInstr),
      function.blocks.val[blockIndex.val]? = some block ∧
      block.instrs.val[instrIndex.val]? = some instruction ∧
      opt.licm.speculatable program fi facts instruction = ok true ∧
      opt.licm.operands_invariant defs.deref loopBody moved instruction = ok true ∧
      opt.ir.instr_side_exit instruction = ok none ∧
      nextCandidates.val = candidates.val ++ [(UScalar.cast .U32 blockIndex, UScalar.cast .U32 instrIndex)] ∧
      nextIndex.val = instrIndex.val + 1 := by
  have unchanged (result : Std.bind (instrIndex + 1#usize)
      (fun index => ok (.cont (moved, candidates, index))) =
      ok (.cont (nextMoved, nextCandidates, nextIndex) :
        Aeneas.Std.ControlFlow (opt.util.BitSet × alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize)
          (opt.util.BitSet × alloc.vec.Vec (Std.U32 × Std.U32)))) : False := by
    rw [bind_eq_ok] at result
    obtain ⟨_, _, result⟩ := result
    simp at result
    exact appended result.2.1.symm
  simp only [opt.licm.licm_loop0_loop1_loop0.body] at scan
  rw [bind_eq_ok] at scan
  obtain ⟨block, blockRead, scan⟩ := scan
  split at scan
  · rw [bind_eq_ok] at scan
    obtain ⟨instruction, instrRead, scan⟩ := scan
    rw [bind_eq_ok] at scan
    obtain ⟨allowed, candidate, scan⟩ := scan
    cases allowed with
    | false => exact (unchanged scan).elim
    | true =>
      change Std.bind (opt.licm.operands_invariant defs.deref loopBody moved instruction) _ = _ at scan
      rw [bind_eq_ok] at scan
      obtain ⟨invariant, operands, scan⟩ := scan
      cases invariant with
      | false => exact (unchanged scan).elim
      | true =>
        change Std.bind (opt.ir.instr_defs instruction (alloc.vec.Vec.new ssa.ValId)) _ = _ at scan
        rw [bind_eq_ok] at scan
        obtain ⟨written, _, scan⟩ := scan
        rw [bind_eq_ok] at scan
        obtain ⟨marked, _, scan⟩ := scan
        simp only [lift, bind_ok] at scan
        rw [bind_eq_ok] at scan
        obtain ⟨updated, pushed, scan⟩ := scan
        rw [bind_eq_ok] at scan
        obtain ⟨next, advance, scan⟩ := scan
        simp at scan
        obtain ⟨_, rfl, rfl⟩ := scan
        obtain ⟨atBlock, blockAt⟩ := vidx_ok _ _ _ blockRead
        obtain ⟨atInstruction, instrAt⟩ := vidx_ok _ _ _ instrRead
        exact ⟨block, instruction,
          (List.getElem?_eq_getElem atBlock).trans (congrArg some blockAt.symm),
          (List.getElem?_eq_getElem atInstruction).trans (congrArg some instrAt.symm),
          candidate, operands, Extracted.Licm.speculatable_no_side_exit candidate,
          push_ok _ _ _ pushed, add1_ok _ _ advance⟩
  · simp at scan


private theorem no_loop_header_exit {instructions : alloc.vec.Vec ssa.SsaInstr}
    {header : Std.Usize}
    (scan : opt.licm.only_jump_to_loop instructions header false 0#usize = ok false) :
    ∀ (index : Nat) instruction target, instructions.val[index]? = some instruction →
      opt.ir.instr_side_exit instruction = ok (some target) →
      UScalar.cast .Usize target ≠ header := by
  unfold opt.licm.only_jump_to_loop at scan
  let noExitThrough (found : Bool) (k : Nat) : Prop :=
    found = false → ∀ (index : Nat), index < k → ∀ instruction target,
      instructions.val[index]? = some instruction →
      opt.ir.instr_side_exit instruction = ok (some target) →
      UScalar.cast .Usize target ≠ header
  have complete : noExitThrough false instructions.val.length := by
    refine loop_ind _ (fun (state : Bool × Std.Usize) => instructions.val.length - state.2.val)
      (fun (found, k) => k.val ≤ instructions.val.length ∧ noExitThrough found k.val)
      (fun found => noExitThrough found instructions.val.length) ?_ _ _ (by simp [noExitThrough]) scan
    rintro ⟨found, k⟩ ⟨bound, earlier⟩
    constructor
    · intro result finished
      simp only [opt.licm.only_jump_to_loop.body] at finished
      split at finished
      · simp [bind_eq_ok] at finished
      · rename_i endOfCode
        have beyond : instructions.val.length ≤ k.val := by simpa using endOfCode
        have exactEnd : k.val = instructions.val.length := by omega
        have same : found = result := by simpa using finished
        simpa only [same, exactEnd] using earlier
    · intro next step
      simp only [opt.licm.only_jump_to_loop.body] at step
      split at step
      · rw [bind_eq_ok] at step
        obtain ⟨instruction, instrRead, step⟩ := step
        rw [bind_eq_ok] at step
        obtain ⟨exit, exitRead, step⟩ := step
        rw [bind_eq_ok] at step
        obtain ⟨nextFlag, flag, step⟩ := step
        rw [bind_eq_ok] at step
        obtain ⟨j, advanced, step⟩ := step
        have nextIndex := add1_ok _ _ advanced
        obtain ⟨inside, instrAt⟩ := vidx_ok _ _ _ instrRead
        simp at step
        subst next
        refine ⟨⟨by omega, ?_⟩, by simp only; omega⟩
        intro clear index before selected target lookup sideExit
        subst nextFlag
        have foundClear : found = false := by
          cases exit with
          | none => simpa only [Result.ok.injEq] using flag
          | some exitTarget =>
            have both : (found || decide (UScalar.cast .Usize exitTarget = header)) = false := by
              simpa only [lift, bind_ok, Result.ok.injEq] using flag
            exact (Bool.or_eq_false_iff.mp both).1
        by_cases prior : index < k.val
        · exact earlier foundClear index prior selected target lookup sideExit
        · have here : index = k.val := by omega
          subst index
          have same : some instruction = some selected :=
            (congrArg some instrAt).trans ((List.getElem?_eq_getElem inside).symm.trans lookup)
          have chosen := Option.some.inj same
          subst selected
          rw [sideExit] at exitRead
          have chosenExit := Result.ok_injective exitRead
          subst exit
          have both : (found || decide (UScalar.cast .Usize target = header)) = false := by
            simpa only [lift, bind_ok, Result.ok.injEq] using flag
          exact of_decide_eq_false (Bool.or_eq_false_iff.mp both).2
      · simp at step
  intro index instruction target lookup sideExit
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp lookup
  exact complete rfl index inside instruction target lookup sideExit

/-- An existing block is reusable as a production preheader only when
its terminator jumps to the header and none of its instructions bypasses
the terminator by taking a side exit directly to that header. -/
theorem production_only_jump_to {block : ssa.SsaBlock} {header : Std.Usize}
    (accepted : opt.licm.only_jump_to block header = ok true) :
    (∃ target args, block.term = .Jump target args ∧ target.val = header.val) ∧
    ∀ (index : Nat) instruction target, block.instrs.val[index]? = some instruction →
      opt.ir.instr_side_exit instruction = ok (some target) →
      UScalar.cast .Usize target ≠ header := by
  simp only [opt.licm.only_jump_to, bind_eq_ok] at accepted
  obtain ⟨terminal, ends, sideExit, scans, checked⟩ := accepted
  have endsWithJump : terminal = true := by cases terminal <;> simp_all
  subst terminal
  have noExit : sideExit = false := by cases sideExit <;> simp_all
  subst sideExit
  refine ⟨?_, no_loop_header_exit scans⟩
  cases term : block.term <;> simp [term, lift, bind_ok] at ends
  case Jump target args =>
    exact ⟨target, args, rfl, ends⟩


noncomputable def reachableOutside (cfg : opt.cfg.Cfg) (loopBody : opt.util.BitSet)
    (predecessor : Std.U32) : Bool := by
  classical
  exact decide
    (opt.util.BitSet.contains loopBody (UScalar.cast .Usize predecessor) = ok false ∧
      opt.cfg.Cfg.reachable cfg (UScalar.cast .Usize predecessor) = ok true)

/-- The actual predecessor scan retains exactly the reachable predecessors
outside the loop and preserves their order in the CFG. -/
theorem production_preheader_filter {header : Std.Usize} {loopBody : opt.util.BitSet}
    {cfg : opt.cfg.Cfg} {predecessors outside : alloc.vec.Vec Std.U32}
    (row : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Std.U32))
      cfg.preds header = ok predecessors)
    (scanned : opt.licm.preheader_loop0 header loopBody cfg (alloc.vec.Vec.new Std.U32) 0#usize =
      ok outside) :
    outside.val = predecessors.val.filter (reachableOutside cfg loopBody) := by
  unfold opt.licm.preheader_loop0 at scanned
  let filter := reachableOutside cfg loopBody
  let seen (accumulated : alloc.vec.Vec Std.U32) (count : Nat) : Prop :=
    accumulated.val = (predecessors.val.take count).filter filter
  refine loop_ind _ (fun (state : alloc.vec.Vec Std.U32 × Std.Usize) =>
    predecessors.val.length - state.2.val)
    (fun (collected, k) => k.val ≤ predecessors.val.length ∧ seen collected k.val)
    (fun answer => answer.val = predecessors.val.filter filter) ?_ _ _ (by simp [seen]) scanned
  rintro ⟨collected, index⟩ ⟨bound, earlier⟩
  constructor
  · intro result doneAt
    simp only [opt.licm.preheader_loop0.body, row, bind_ok] at doneAt
    split at doneAt
    · simp [bind_eq_ok] at doneAt
    · rename_i complete
      have pastEnd : predecessors.val.length ≤ index.val := by simpa using complete
      have same : collected = result := by simpa using doneAt
      rw [← same]
      simpa only [seen, List.take_of_length_le pastEnd] using earlier
  · intro next step
    simp only [opt.licm.preheader_loop0.body, row, bind_ok] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨predecessor, read, step⟩ := step
      simp only [lift, bind_ok] at step
      rw [bind_eq_ok] at step
      obtain ⟨member, inLoop, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨updated, added, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨nextIndex, advanced, step⟩ := step
      simp at step
      subst next
      obtain ⟨inside, found⟩ := vidx_ok _ _ _ read
      have nextAt := add1_ok _ _ advanced
      refine ⟨⟨by omega, ?_⟩, by simp only; omega⟩
      change updated.val = (predecessors.val.take nextIndex.val).filter filter
      rw [nextAt, List.take_succ_eq_append_getElem inside, List.filter_append, ← found, ← earlier]
      cases member with
      | true =>
        have same : collected = updated := by simpa using added
        simp [← same, filter, reachableOutside, inLoop]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_eq_ok] at added
        obtain ⟨reachable, checked, added⟩ := added
        cases reachable with
        | false =>
          have same : collected = updated := by simpa using added
          simp [← same, filter, reachableOutside, checked]
        | true =>
          simp only [↓reduceIte] at added
          simp [push_ok _ _ _ added, filter, reachableOutside, inLoop, checked]
    · simp at step

/-- If the extracted predecessor scan finds one block and that block
passes the reuse guard, the optimizer chooses it without editing the CFG. -/
theorem production_reuses_preheader {program : ssa.SsaProgram} {fi header : Std.Usize}
    {facts : opt.facts.Facts} {loopBody : opt.util.BitSet}
    {function : ssa.SsaFunction} {cfg : opt.cfg.Cfg}
    {outside : alloc.vec.Vec Std.U32} {predecessor : Std.U32} {block : ssa.SsaBlock}
    (functionAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
      program.functions fi = ok function)
    (built : opt.cfg.build function = ok cfg)
    (scanned : opt.licm.preheader_loop0 header loopBody cfg (alloc.vec.Vec.new Std.U32) 0#usize =
      ok outside)
    (one : outside.val = [predecessor])
    (blockAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
      function.blocks (UScalar.cast .Usize predecessor) = ok block)
    (onlyJump : opt.licm.only_jump_to block header = ok true) :
    opt.licm.preheader program fi facts header loopBody =
      ok (some (UScalar.cast .Usize predecessor), program, facts) := by
  have nonempty : alloc.vec.Vec.is_empty outside = ok false := by simp [alloc.vec.Vec.is_empty, one]
  have length : outside.len = 1#usize := by
    apply UScalar.eq_of_val_eq
    simp [one]
  have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      outside 0#usize = ok predecessor := by
    rw [alloc.vec.Vec.index_slice_index]
    simp [alloc.vec.Vec.index_usize, one]
  simp only [opt.licm.preheader, functionAt, built, scanned, nonempty, length, read,
    lift, bind_ok, blockAt, onlyJump, Bool.false_eq_true, ↓reduceIte]


/-- A forwarded edge through an appended preheader has the same visible
jump trace. The hop back to the original header may consume a reduction,
even when the original edge was forward. -/
theorem forward_jump_via_appended_preheader (runtime : Runtime World) (state : State World)
    (header preheader : Nat) (forward : state.frame.point.pc < header) (appended : header < preheader) :
    jump runtime state header = .next [] (state.atPc header) ∧
    jump runtime state preheader = .next [] (state.atPc preheader) ∧
    ∃ trace budget,
      jump runtime (state.atPc preheader) header =
        .next trace { state.atPc header with process := { state.process with reds := budget } } ∧
      eraseRuntimeEvents trace = [] ∧
      (trace, budget) = Spec.charge runtime.sliceReds state.process.reds 1 := by
  have forwardToPreheader := Nat.lt_trans forward appended
  refine ⟨by simp only [jump, ite_eq_right (Nat.not_le_of_gt forward)],
    by simp only [jump, ite_eq_right (Nat.not_le_of_gt forwardToPreheader)], ?_⟩
  have backward : header ≤ (state.atPc preheader).frame.point.pc := Nat.le_of_lt appended
  let charged := Spec.charge runtime.sliceReds state.process.reds 1
  refine ⟨charged.1, charged.2, ?_, ?_, rfl⟩
  · simp only [jump, ite_eq_left backward, State.charge]
    rfl
  · unfold charged Spec.charge
    split <;> rfl

end BeamcProofs.Opt.FullPassSound.Licm
