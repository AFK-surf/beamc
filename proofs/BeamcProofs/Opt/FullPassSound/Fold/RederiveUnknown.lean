import BeamcProofs.Opt.FullPassSound.Dce.DefinitionSites
import BeamcProofs.Opt.FullPassSound.Fold.Rederive
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceNumericTransfers
import BeamcProofs.Opt.FullPassSound.Fold.CheckedClaims

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Gvn Spec FullSsa FullMachine
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Extracted.CoreToFullSsa (blockPc operand slot)

private theorem stored_fact_read {facts : opt.facts.Facts} {fi : Usize}
    {dst : ssa.ValId} {fact : witness.ValFact}
    (read : opt.facts.Facts.val facts fi dst = ok fact) :
    (storedValueFact facts fi dst).getD .Any = fact := by
  unfold opt.facts.Facts.val at read
  rw [bind_eq_ok] at read
  obtain ⟨table, indexed, read⟩ := read
  have stored := vector_index.mp indexed
  rw [FactsCheckProofs.get_eq, FactsCheckProofs.deref_val,
    FactsCheckProofs.getP, List.getD_eq_getElem?_getD] at read
  simpa only [storedValueFact, stored, Option.bind_some] using Result.ok_injective read

/-- An instruction's unknown destination fact can become more precise
only through the transfer of that unique source definition. -/
private theorem rederive_keeps_unknown {realized : Nat → Nat → FullVal → Prop}
    {p : ssa.SsaProgram} {fi : Usize} {before after : opt.facts.Facts}
    {f : ssa.SsaFunction} {row column : Nat} {block : ssa.SsaBlock}
    {instruction : ssa.SsaInstr} {dst : ssa.ValId}
    (atFunction : p.functions.val[fi.val]? = some f)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? = some instruction)
    (defined : dst ∈ verifierDestinations instruction)
    (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (transfers : RederiveTransfers realized p fi before)
    (known : ValueFacts realized before.vals)
    (unknown : (storedValueFact before fi dst).getD .Any = .Any)
    (transferUnknown : ∀ {facts : opt.facts.Facts} {table : TransferOutputs}
      {learned : TransferOutputs} {destinations : TransferDestinations}
      {index : Nat} {fact : witness.ValFact},
      ValueFacts realized facts.vals → facts.vals.val[fi.val]? = some table →
      opt.facts.transfer f p.literals.deref instruction table.deref facts.rets.deref
        (alloc.vec.Vec.new witness.ValFact) = ok learned →
      opt.ir.instr_defs instruction (alloc.vec.Vec.new ssa.ValId) = ok destinations →
      destinations.val[index]? = some dst → learned.val[index]? = some fact → fact = .Any)
    (run : opt.fold.rederive p fi before = ok after) :
    (storedValueFact after fi dst).getD .Any = .Any := by
  let holds (facts : opt.facts.Facts) := (storedValueFact facts fi dst).getD .Any = .Any
  let predicate (function slot : Nat) (fact : witness.ValFact) :=
    function = fi.val → slot = dst.val → fact = .Any
  have toSlots {facts : opt.facts.Facts} (noneLearned : holds facts) : SlotFacts predicate facts.vals := by
    intro i j table fact atI atJ sameI sameJ
    subst i
    subst j
    simpa only [holds, storedValueFact, atI, Option.bind_some, atJ, Option.getD_some] using noneLearned
  have fromSlots {facts : opt.facts.Facts} (slots : SlotFacts predicate facts.vals) : holds facts := by
    unfold holds storedValueFact
    cases atI : facts.vals.val[fi.val]? with
    | none => rfl
    | some table =>
      rw [Option.bind_some]
      cases atJ : table.val[dst.val]? with
      | none => rfl
      | some fact => exact slots atI atJ rfl rfl
  have invariant : RederiveInvariant realized p fi holds := by
    constructor
    · intro source r candidate a b atSource candidateAt step current sound
      cases Option.some.inj (atFunction.symm.trans atSource)
      obtain ⟨actual, table, actualAt, tableAt, computed, destinations, updates, _⟩ := step.transfer
      refine fromSlots (merge_instruction_slot_facts (toSlots sound) ?_ ?_ updates)
      · intro index value fact atDest atFact _ equalsSlot
        have same : value = dst := UScalar.eq_of_val_eq equalsSlot
        subst value
        have otherDefines : dst ∈ verifierDestinations actual := by
          rw [← Dce.production_destinations destinations]
          exact List.mem_of_getElem? atDest
        obtain ⟨sameRow, sameColumn⟩ :=
          unique_instruction_destination unique atRow candidateAt atInstruction actualAt defined otherDefines
        have sameBlock := Option.some.inj (atRow.symm.trans (sameRow.symm ▸ candidateAt))
        subst candidate
        have sameInstruction := Option.some.inj (atInstruction.symm.trans (sameColumn.symm ▸ actualAt))
        subst actual
        exact transferUnknown current tableAt computed destinations atDest atFact
      · intro slot old fact result oldUnknown factUnknown meet _ sameSlot
        cases oldUnknown rfl sameSlot
        cases factUnknown rfl sameSlot
        have knownMeet : opt.fold.meet .Any .Any = ok .Any := by
          simp [opt.fold.meet, opt.facts.meet, opt.facts.leq]
        exact Result.ok_injective (meet.symm.trans knownMeet)
    · intro source cfg defs edges r candidate a b atSource candidateAt parameters untouched sound
      cases Option.some.inj (atFunction.symm.trans atSource)
      have notParameter := instruction_destination_not_parameter unique atRow candidateAt atInstruction defined
      simpa only [holds, untouched dst notParameter] using sound
  exact (production_rederive_keep transfers known unknown invariant run).2.1

/-- Unchecked raw arithmetic with a materializable final fact has a
successful reference evaluation. An overflow would keep its initial and
rederived destination facts unknown. -/
theorem rederived_raw_arithmetic_evaluates {p : ssa.SsaProgram} {f : ssa.SsaFunction} {fi : Usize}
    {program : Program} {base row column : Nat} {block : ssa.SsaBlock}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    {state : State World} {process : Process World} {args : List FullVal} {body : PrimBlock}
    {callers : List Continuation} {op : I64Op} {dst lhs rhs : ssa.ValId}
    {a b : Int64} {before after : opt.facts.Facts}
    (atFunction : p.functions.val[fi.val]? = some f)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? = some (arithmeticInstruction op dst lhs rhs))
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (typed : f.val_types.val[dst.val]? = some .I64)
    (compiled : Extracted.CoreToFullSsa.instr f base code.entry.params.val
      (arithmeticInstruction op dst lhs rhs) code.link = some (.prim body))
    (reached : ProgramReachable runtime program state)
    (history : ReachableReferenceRun code.cfg runtime program process args callers state)
    (pc : state.frame.point.pc = blockPc f base row + column)
    (leftRead : (operand code.entry.params.val lhs).read state.frame.regs = some (.i64 a))
    (rightRead : (operand code.entry.params.val rhs).read state.frame.regs = some (.i64 b))
    (initialClaim : (storedValueFact before fi dst).getD .Any = .Any ∨
      opt.util.BitSet.contains before.accepted fi = ok true ∧
        FactsCheckProofs.InstrOK p fi.val (arithmeticInstruction op dst lhs rhs) before)
    (transfers : RederiveTransfers (ReferenceSlotValues code runtime fi) p fi before)
    (known : ValueFacts (ReferenceSlotValues code runtime fi) before.vals)
    (run : opt.fold.rederive p fi before = ok after)
    {claimed : witness.ValFact} (finalRead : opt.facts.Facts.val after fi dst = ok claimed)
    (useful : claimed ≠ .Any) :
    ∃ operands value, body.args.mapM (Operand.read state.frame.regs) = some operands ∧
      body.op.eval runtime state.currentModule state.process operands = .values [value] state.process [] ∧
      MaterializationRep f dst value := by
  cases Block.prim.inj (reference_unchecked_raw_body typed compiled)
  by_cases fitsRaw : Int64.minValue.toInt ≤ op.eval a.toInt b.toInt ∧
      op.eval a.toInt b.toInt ≤ Int64.maxValue.toInt
  · refine ⟨[.i64 a, .i64 b], .i64 (Int64.ofInt (op.eval a.toInt b.toInt)), ?_, ?_, typed⟩
    · simp [leftRead, rightRead]
    change (if _ then _ else _) = _
    rw [ite_eq_left fitsRaw]
  have failed : Prim.eval runtime state.currentModule state.process (.checkedI64 op) [.i64 a, .i64 b] =
      .failed ⟨.error, .atom atomBadarith, .nil⟩ state.process [] := by
    change (if _ then _ else _) = _
    rw [ite_eq_right fitsRaw]
  exfalso
  apply useful
  have leftSound {facts : opt.facts.Facts} {table : TransferOutputs} {fact : witness.ValFact}
      (sound : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
      (stored : facts.vals.val[fi.val]? = some table)
      (read : opt.facts.get table.deref lhs = ok fact) : FactsProofs.gamma fact (.int a.toInt) :=
    reference_operand_at_write verified fits edgesFit atRow atInstruction compiled sound stored reached history
      pc List.mem_cons_self leftRead read
  have rightSound {facts : opt.facts.Facts} {table : TransferOutputs} {fact : witness.ValFact}
      (sound : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
      (stored : facts.vals.val[fi.val]? = some table)
      (read : opt.facts.get table.deref rhs = ok fact) : FactsProofs.gamma fact (.int b.toInt) :=
    reference_operand_at_write verified fits edgesFit atRow atInstruction compiled sound stored reached history
      pc (List.mem_cons_of_mem _ List.mem_cons_self) rightRead read
  have startUnknown : (storedValueFact before fi dst).getD .Any = .Any := by
    rcases initialClaim with unknown | ⟨accepted, checked⟩
    · exact unknown
    cases stored : before.vals.val[fi.val]? with
    | none => simp [storedValueFact, stored]
    | some table =>
      let left := FactsCheckProofs.getP table.val lhs
      let right := FactsCheckProofs.getP table.val rhs
      let claim := FactsCheckProofs.getP table.val dst
      have leftGet : opt.facts.get table.deref lhs = ok left := by
        rw [FactsCheckProofs.get_eq, FactsCheckProofs.deref_val]
      have rightGet : opt.facts.get table.deref rhs = ok right := by
        rw [FactsCheckProofs.get_eq, FactsCheckProofs.deref_val]
      have claimGet : opt.facts.get table.deref dst = ok claim := by
        rw [FactsCheckProofs.get_eq, FactsCheckProofs.deref_val]
      have read : opt.facts.Facts.val before fi dst = ok claim := by
        unfold opt.facts.Facts.val
        rw [vector_index.mpr stored, bind_ok, claimGet]
      rw [stored_fact_read read]
      by_contra useful
      obtain ⟨certified, test⟩ := checked_arithmetic_range checked accepted atFunction stored
        leftGet rightGet claimGet useful
      rw [checked_i64_eval_of_facts op a b test (leftSound known stored leftGet)
        (rightSound known stored rightGet) runtime state.currentModule state.process] at failed
      cases failed
  have defined : dst ∈ verifierDestinations (arithmeticInstruction op dst lhs rhs) := by
    cases op <;> exact List.mem_cons_self
  have kept := rederive_keeps_unknown atFunction atRow atInstruction defined
    (verified_unique_destinations verified fits) transfers known startUnknown ?_ run
  · rw [stored_fact_read finalRead] at kept
    exact kept
  · intro facts table learned destinations index fact sound stored transferred defines found output
    let left := FactsCheckProofs.getP table.val lhs
    let right := FactsCheckProofs.getP table.val rhs
    have leftGet : opt.facts.get table.deref lhs = ok left := by
      rw [FactsCheckProofs.get_eq, FactsCheckProofs.deref_val]
    have rightGet : opt.facts.get table.deref rhs = ok right := by
      rw [FactsCheckProofs.get_eq, FactsCheckProofs.deref_val]
    have onlyDst : destinations.val = [dst] := by
      cases op <;> exact push_ok _ _ _ defines
    have transfer : ∃ result, opt.facts.arith_fact (i64ArithmeticCode op) left right false = ok result ∧
        learned.val = [result] := by
      cases op <;> simp only [arithmeticInstruction, i64ArithmeticCode, opt.facts.transfer,
        leftGet, rightGet, bind_ok] at transferred ⊢
      all_goals
        change Std.bind (opt.facts.arith_fact _ left right false) _ = _ at transferred
        rw [bind_eq_ok] at transferred
        obtain ⟨calculated, computation, pushed⟩ := transferred
        exact ⟨calculated, computation, push_ok _ _ _ pushed⟩
    obtain ⟨result, computation, contents⟩ := transfer
    have noFact := raw_overflow_produces_no_fact failed (leftSound sound stored leftGet)
      (rightSound sound stored rightGet) computation
    have first : index = 0 := by
      have inside := (List.getElem?_eq_some_iff.mp found).1
      rw [onlyDst] at inside
      simpa using inside
    subst index
    rw [contents, noFact] at output
    exact (Option.some.inj output).symm

end BeamcProofs.Opt.FullPassSound.Fold
