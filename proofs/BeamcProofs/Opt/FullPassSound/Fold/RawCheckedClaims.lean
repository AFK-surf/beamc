import BeamcProofs.Opt.FullPassSound.Fold.InstalledReads
import BeamcProofs.Opt.FullPassSound.Fold.InstalledCleanup
import BeamcProofs.Opt.FullPassSound.Fold.CheckedClaims
import BeamcProofs.Opt.FullPassSound.Fold.LocalFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open BeamcProofs.Ssa (push_ok)
open CoreToFullSsa (operand)
open FactsCheckProofs (getP)
open FactsProofs (gamma)

private theorem raw_overflow_unknown_in_checked_table {f : ssa.SsaFunction}
    {lits : Slice ssa.LitNode} {table : Slice witness.ValFact}
    {rets : Slice (alloc.vec.Vec witness.ValFact)} {op : I64Op} {dst lhs rhs : ssa.ValId}
    {left right : Int64} {runtime : Runtime World} {modAtom : Nat} {process : Process World}
    (checked : LocalDefinitionFacts f lits table rets (arithmeticInstruction op dst lhs rhs))
    (leftSound : gamma (getP table.val lhs) (.int left.toInt))
    (rightSound : gamma (getP table.val rhs) (.int right.toInt))
    (fails : Prim.eval runtime modAtom process (.checkedI64 op) [.i64 left, .i64 right] =
      .failed ⟨.error, .atom atomBadarith, .nil⟩ process []) :
    getP table.val dst = .Any := by
  by_contra useful
  obtain ⟨result, writes, calculated, defined, covers⟩ := checked
  have outs : writes.val = [dst] := by
    cases op <;> exact push_ok _ _ _ defined
  have stored : writes.val[0]? = some dst := by rw [outs]; rfl
  have leftGet : opt.facts.get table lhs = ok (getP table.val lhs) := FactsCheckProofs.get_eq ..
  have rightGet : opt.facts.get table rhs = ok (getP table.val rhs) := FactsCheckProofs.get_eq ..
  obtain ⟨_, tested⟩ := arithmetic_range_of_transfer calculated leftGet rightGet (covers stored) useful
  rw [checked_i64_eval_of_facts op left right tested leftSound rightSound runtime modAtom process] at fails
  cases fails

/-- The exact checker rejects an informative destination claim when the
actual raw operands overflow in that same reachable activation. -/
theorem CheckedActivation.raw_overflow_unknown
    {program : Program} {f : ssa.SsaFunction} {base : Nat} {runtime : Runtime World}
    {state : State World} {code : ReferenceFunctionCode program f base}
    {values : Slice witness.ValFact} {defs : Slice opt.cfg.DefSite}
    {lits : Slice ssa.LitNode} {rets : Slice (alloc.vec.Vec witness.ValFact)}
    (active : CheckedActivation code values defs state)
    {op : I64Op} {dst lhs rhs : ssa.ValId} {left right : Int64}
    (checked : LocalDefinitionFacts f lits values rets (arithmeticInstruction op dst lhs rhs))
    (leftScope : ReferenceValueInScope code lhs state.frame.point.pc)
    (rightScope : ReferenceValueInScope code rhs state.frame.point.pc)
    (leftRead : (operand code.entry.params.val lhs).read state.frame.regs = some (.i64 left))
    (rightRead : (operand code.entry.params.val rhs).read state.frame.regs = some (.i64 right))
    (fails : Prim.eval runtime state.currentModule state.process (.checkedI64 op) [.i64 left, .i64 right] =
      .failed ⟨.error, .atom atomBadarith, .nil⟩ state.process []) :
    getP values.val dst = .Any :=
  raw_overflow_unknown_in_checked_table checked (active.known leftScope leftRead)
    (active.known rightScope rightRead) fails

private theorem stored_fact_from_table {facts : opt.facts.Facts} {fi : Usize}
    {table : alloc.vec.Vec witness.ValFact} {id : ssa.ValId}
    (read : facts.vals.val[fi.val]? = some table) :
    (storedValueFact facts fi id).getD .Any = getP table.val id := by
  simp only [storedValueFact, read, Option.bind_some, getP, List.getD_eq_getElem?_getD]

theorem InstalledActivation.raw_overflow_unknown
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {runtime : Runtime World}
    {program : Program} {state : State World}
    (active : InstalledActivation core facts runtime program state)
    {site : Licm.SourcePoint active.fn}
    {op : I64Op} {dst lhs rhs : ssa.ValId} {left right : Int64}
    (atPc : site.pc active.base = state.frame.point.pc)
    (atInstruction : site.block.instrs.val[site.column]? = some (arithmeticInstruction op dst lhs rhs))
    (leftScope : ReferenceValueInScope active.code lhs state.frame.point.pc)
    (rightScope : ReferenceValueInScope active.code rhs state.frame.point.pc)
    (leftRead : (operand active.code.entry.params.val lhs).read state.frame.regs = some (.i64 left))
    (rightRead : (operand active.code.entry.params.val rhs).read state.frame.regs = some (.i64 right))
    (fails : Prim.eval runtime state.currentModule state.process (.checkedI64 op) [.i64 left, .i64 right] =
      .failed ⟨.error, .atom atomBadarith, .nil⟩ state.process []) :
    (storedValueFact facts active.fi dst).getD .Any = .Any := by
  rw [stored_fact_from_table active.stored]
  cases active.checked with
  | downgraded _ allAny =>
    rw [getP, List.getD_eq_getElem?_getD]
    cases read : active.table.val[dst.val]? with
    | none => rfl
    | some fact => exact allAny fact (List.mem_of_getElem? read)
  | accepted check evidence =>
    obtain ⟨current⟩ := evidence
    have same := Licm.SourcePoint.pc_injective (atPc.trans current.pc.symm)
    subst site
    have entryAt : active.fn.blocks.val[0]? = some active.code.entry := by
      simpa only [List.head?_eq_getElem?] using active.code.entryRead
    have seen := check.walked.covers (List.getElem?_eq_some_iff.mp entryAt).1 current.executable
    obtain ⟨inside, sameInstruction⟩ := List.getElem?_eq_some_iff.mp atInstruction
    have checked : FactsCheckProofs.InstrOK core active.fi.val (arithmeticInstruction op dst lhs rhs) facts :=
      sameInstruction ▸ (check.block current.point.atRow seen).1 current.point.column inside
    have rule := LocalDefinitionFacts.of_instr_ok checked active.source active.stored check.accepted
    have unknown := current.raw_overflow_unknown rule leftScope rightScope leftRead rightRead fails
    simpa only [FactsCheckProofs.deref_val] using unknown

/-- When a reachable unchecked operation overflows, the local checker
keeps its candidate destination unrestricted at that exact coordinate. -/
theorem CheckedActivation.local_raw_overflow_unknown
    {core : ssa.SsaProgram} {program : Program} {f : ssa.SsaFunction}
    {base : Nat} {runtime : Runtime World} {state : State World} {code : ReferenceFunctionCode program f base}
    {candidate : alloc.vec.Vec witness.ValFact} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {rets : Slice (alloc.vec.Vec witness.ValFact)}
    (active : CheckedActivation code candidate.deref defs.deref state)
    (validated : opt.fold.local_inductive f core.literals.deref defs.deref candidate.deref rets = ok true)
    {site : Licm.SourcePoint f} {op : I64Op} {dst lhs rhs : ssa.ValId} {left right : Int64}
    (atPc : site.pc base = state.frame.point.pc)
    (atInstruction : site.block.instrs.val[site.column]? = some (arithmeticInstruction op dst lhs rhs))
    (leftScope : ReferenceValueInScope code lhs state.frame.point.pc)
    (rightScope : ReferenceValueInScope code rhs state.frame.point.pc)
    (leftRead : (operand code.entry.params.val lhs).read state.frame.regs = some (.i64 left))
    (rightRead : (operand code.entry.params.val rhs).read state.frame.regs = some (.i64 right))
    (fails : Prim.eval runtime state.currentModule state.process (.checkedI64 op) [.i64 left, .i64 right] =
      .failed ⟨.error, .atom atomBadarith, .nil⟩ state.process []) :
    getP candidate.val dst = .Any := by
  have same := Licm.SourcePoint.pc_injective (atPc.trans active.pc.symm)
  subst site
  have checks := local_inductive_checks_reached_blocks validated active.point.atRow active.executable
  have unknown := active.raw_overflow_unknown (checks.instructions atInstruction) leftScope rightScope
    leftRead rightRead fails
  simpa only [FactsCheckProofs.deref_val] using unknown

/-- Cleaning the checked table can only keep an unknown destination
unknown. This also covers slots outside the value row. -/
theorem InstalledCleanup.keeps_unknown {core : ssa.SsaProgram} {round cleaned : opt.facts.Facts}
    {fi : Usize} {dst : ssa.ValId} (cleanup : InstalledCleanup core round cleaned)
    (old : (storedValueFact round fi dst).getD .Any = .Any) :
    (storedValueFact cleaned fi dst).getD .Any = .Any := by
  classical
  unfold storedValueFact
  cases atRow : cleaned.vals.val[fi.val]? with
  | none => rfl
  | some table =>
    rw [Option.bind_some]
    cases atSlot : table.val[dst.val]? with
    | none => rfl
    | some claim =>
      obtain ⟨defs, _, rows⟩ := cleanup.slots (fi := fi.val)
      obtain ⟨previous, stored, _, slots⟩ := rows atRow
      by_cases dead : DeadFactSlot round fi.val defs dst.val
      · exact (slots atSlot).1 dead
      · rw [storedValueFact, stored, Option.bind_some, (slots atSlot).2 dead] at old
        exact old

end BeamcProofs.Opt.FullPassSound.Fold
