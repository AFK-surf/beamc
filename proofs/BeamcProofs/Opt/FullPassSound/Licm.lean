import BeamcProofs.Opt.Extracted.Licm
import BeamcProofs.Opt.FactsSound
import BeamcProofs.Opt.FullPassSound.Motion

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok vidx_ok)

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

end BeamcProofs.Opt.FullPassSound.Licm
