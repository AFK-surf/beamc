import BeamcProofs.Opt.Extracted.SroaEditLock
/-
  The edited caller's reads.

  A read of the edited caller reads the same register as the caller, unless
  it reads a dropped destination, which the edit replaces by its
  projection's result. The view gives the same value either way
  (`CallEdit.read_id`): a fixed read is no result, no dropped destination
  and not the tuple; a replaced read is in scope of its projection, so the
  call dominates it and the source destination holds the tuple's element
  (`CallEdit.call_dom`, `TupleSite.forwarded_value`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)
open SinkLayout (UniqueDefs)

variable {World : Type}

/-- **A reference run sits at a reached position.** -/
theorem reference_position {g : ssa.SsaFunction} {program : Program} {base : Nat}
    (code : ReferenceFunctionCode program g base)
    {runtime : Runtime World} {process : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} (run : ReferenceRun code.cfg runtime program process args callers state) :
    ∃ u, Valid g u ∧ state.frame.point.pc = posPc g base u ∧ PReach g u := by
  induction run with
  | entry =>
    obtain ⟨zeroBlk, zeroAt⟩ : ∃ blk, g.blocks.val[0]? = some blk := by
      have head := code.entryRead
      rw [List.head?_eq_getElem?] at head
      exact ⟨_, head⟩
    refine ⟨(0, 0), ⟨(List.getElem?_eq_some_iff.mp zeroAt).1, Nat.zero_le _⟩, ?_, .refl⟩
    change base = blockPc g base 0 + 0
    simp [blockPc]
  | @take before after writes earlier transfer edge ih =>
    obtain ⟨u, uValid, uPc, uReach⟩ := ih
    have inside := earlier.functionRun.inFunction code.closed
    obtain ⟨u0, w, u0Valid, wValid, pIs, qIs, posEdge, _, _⟩ := cfg_pos code inside edge
    obtain rfl := pos_pc_inj u0Valid uValid (pIs.symm.trans uPc)
    exact ⟨w, wValid, qIs, uReach.tail posEdge⟩

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}
  (edit : CallEdit before after gi fi wid arity tuple) (p0 : ssa.SsaProgram)

/-- A dropped projection and the edited call form a tuple site. -/
def CallEdit.tupleSite {d : ssa.ValId} {i : U32} {rowG colG : Nat} {getBlock : ssa.SsaBlock}
    (getAt : edit.caller.blocks.val[rowG]? = some getBlock)
    (getInstr : getBlock.instrs.val[colG]? = some (.TupleGet d tuple i)) : TupleSite edit.caller tuple d i where
  callRow := edit.block.val
  callCol := edit.index.val
  callBlock := edit.old
  callAt := edit.oldAt
  call := edit.original
  callInstr := edit.originalAt
  single := by
    obtain ⟨ids, callee, single, shape⟩ := edit.onlyResult
    exact ⟨ids, callee, edit.args, edit.fail, shape, single⟩
  getRow := rowG
  getCol := colG
  getBlock := getBlock
  getAt := getAt
  getInstr := getInstr

/-- **The call dominates every read of a dropped destination.** -/
theorem CallEdit.call_dom (unique : UniqueDefs edit.caller) (inScope : PScoped edit.caller) {d : ssa.ValId}
    {i : U32} (dropped : Dropped edit.caller.blocks tuple d i) {u : Pos} (reached : PReach edit.caller u)
    (defined : PDefBefore edit.caller d u) : PDom edit.caller (edit.block.val, edit.index.val + 1) u := by
  obtain ⟨row, member, get⟩ := dropped
  obtain ⟨rowG, getAt⟩ := List.getElem?_of_mem member
  obtain ⟨colG, getInstr⟩ := List.getElem?_of_mem get
  let ts := edit.tupleSite getAt getInstr
  obtain ⟨b', p', definesD, domD⟩ := defined
  obtain ⟨sameB, sameP⟩ := SinkLayout.Defines.unique unique definesD ts.defines_get
  have domD' : PDom edit.caller (rowG, colG + 1) u := by
    rw [sameB, sameP] at domD
    exact domD
  have reachedG : PReach edit.caller (rowG, colG) := (reached.of_dom domD').pred
  obtain ⟨usG, listedG, valG⟩ := tuple_get_uses d tuple i
  obtain ⟨b'', p'', definesT, domT⟩ :=
    inScope rowG row getAt colG _ usG getInstr reachedG listedG tuple (by rw [valG]; simp)
  obtain ⟨sameB', sameP'⟩ := SinkLayout.Defines.unique unique definesT ts.defines_call
  have domT' : PDom edit.caller (edit.block.val, edit.index.val + 1) (rowG, colG) := by
    rw [sameB', sameP'] at domT
    exact domT
  exact (dom_succ domT').trans domD'

/-- **A rewritten read of a value gives what the source read gives.** -/
theorem CallEdit.read_id (entry : List ssa.ValId) (room : Room after) (unique : UniqueDefs edit.caller)
    (below : DefsBelow edit.caller) {pc : Nat} {tregs sregs : RegFile}
    (regs : edit.EditRegs p0 entry pc tregs sregs) {v : ssa.ValId}
    (low : v.val < edit.caller.val_types.val.length) (notTuple : v ≠ tuple)
    (forwarded : ∀ i, Dropped edit.caller.blocks tuple v i → edit.CallDom p0 pc ∧ Fresh entry tuple v i.val sregs)
    {val : FullVal} (found : (rewriteReferenceOperand entry edit.aliases (CoreToFullSsa.operand entry v)).read tregs =
      some val) :
    (CoreToFullSsa.operand entry v).read sregs = some val := by
  rw [rewrite_reference_operand] at found
  simp only [CoreToFullSsa.operand, Operand.read] at found ⊢
  rcases edit.lookup_cases unique below room v with ⟨fixed, notDropped⟩ | ⟨i, w, dropped, wAt, replaced⟩
  · rw [show replacementId edit.aliases v = v from fixed] at found
    refine regs.1 _ val found ?_ ?_ ?_
    · intro member
      obtain ⟨w, wMember, same⟩ := List.mem_map.mp member
      obtain rfl := CoreToFullSsa.slot_injective _ same
      obtain ⟨j, wAt⟩ := List.getElem?_of_mem wMember
      have := (edit.results_fresh room wAt).1
      omega
    · rintro ⟨d, i, dropped, same⟩
      obtain rfl := CoreToFullSsa.slot_injective _ same
      exact notDropped i dropped
    · intro same
      exact notTuple (CoreToFullSsa.slot_injective _ same)
  · rw [show replacementId edit.aliases v = w from replaced] at found
    obtain ⟨dominated, elements, value, tupleRead, element, valueRead⟩ := forwarded i dropped
    obtain ⟨vs, tupleRead', _, elements'⟩ := regs.2 dominated
    have element' := elements' i.val _ val (by simp [wAt]) found
    rw [tupleRead] at tupleRead'
    cases Option.some.inj tupleRead'
    rw [element] at element'
    cases Option.some.inj element'
    exact valueRead

end BeamcProofs.Opt.Extracted.Sroa
