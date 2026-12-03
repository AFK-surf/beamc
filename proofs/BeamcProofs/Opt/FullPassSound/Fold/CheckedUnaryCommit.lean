import BeamcProofs.Opt.FullPassSound.Fold.CheckedWrites
import BeamcProofs.Opt.FullPassSound.Fold.CheckedPrimitiveCommit

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand slot)
open FactsCheckProofs (InstrOK getP)
open Compaction (blockOperands)

inductive CheckedConversionOpcode (dst src : ssa.ValId) : ssa.SsaInstr → Prop where
  | box : CheckedConversionOpcode dst src (.BoxI64 dst src)
  | unbox (failure : ssa.BlockId) : CheckedConversionOpcode dst src (.UnboxI64 dst src failure)

/-- Integer box and unbox commit their actual value on the successful
reference continuation. The verified operand read supplies the fact. -/
theorem ScopedFacts.commit_conversion
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {opcode : ssa.SsaInstr} {body : PrimBlock} {table : alloc.vec.Vec witness.ValFact}
    {dst src : ssa.ValId} {runtime : Runtime World} {before after : State World}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32) (rows : f.blocks.val.length ≤ 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (conversion : CheckedConversionOpcode dst src opcode)
    (lowered : CoreToFullSsa.instr f base code.entry.params.val opcode code.link = some (.prim body))
    (current : before.frame.point.pc = site.pc base)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (inModule : before.currentModule = f.mod_atom.val)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (known : ScopedFacts code table.deref before.frame.point.pc before.frame.regs)
    (checked : InstrOK core fi.val opcode facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (tableAt : facts.vals.val[fi.val]? = some table) :
    ScopedFacts code table.deref after.frame.point.pc after.frame.regs := by
  have operation : ∃ prim : Prim, body.op = prim ∧ body.args = [operand code.entry.params.val src] ∧
      body.replacements = [slot code.entry.params.val dst] := by
    cases conversion with
    | box => cases Option.some.inj lowered; exact ⟨.boxI64, rfl, rfl, rfl⟩
    | unbox fail =>
      obtain ⟨exit, _, shape⟩ := Option.bind_eq_some_iff.mp lowered
      cases Option.some.inj shape
      exact ⟨.unboxI64, rfl, rfl, rfl⟩
  obtain ⟨prim, _, argShape, writes⟩ := operation
  have scope := code.instruction_reads_scope verified fits edgesFit site.atRow found lowered
    (id := src) (by simp [blockOperands, argShape])
  change ReferenceValueInScope code src (site.pc base) at scope
  rw [← current] at scope
  intro observedId observedValue currentScope readAfter
  refine known.commit_primitive verified fits rows found lowered current adjacent inModule edge transfer ?_
    currentScope readAfter
  intro args results process trace read evaluated length index valId value dest valueAt
  rw [argShape] at read
  cases observed : (operand code.entry.params.val src).read before.frame.regs with
  | none => simp [observed] at read
  | some input =>
    have inputs : args = [input] := by simpa [observed] using read.symm
    subst args
    rw [writes, List.length_singleton] at length
    obtain ⟨result, one⟩ := List.length_eq_one_iff.mp length.symm
    subst results
    have existsValue := List.mem_singleton.mp (List.mem_of_getElem? valueAt)
    subst result
    have singleton : verifierDestinations opcode = [dst] := by cases conversion <;> rfl
    rw [singleton] at dest
    have same := List.mem_singleton.mp (List.mem_of_getElem? dest)
    subst valId
    have inputFact := known scope observed
    rw [FactsCheckProofs.deref_val] at inputFact ⊢
    cases conversion with
    | box =>
      cases Option.some.inj lowered
      exact checked_box_result checked accepted tableAt inputFact evaluated
    | unbox fail =>
      obtain ⟨exit, _, shape⟩ := Option.bind_eq_some_iff.mp lowered
      cases Option.some.inj shape
      exact checked_unbox_result checked accepted tableAt inputFact evaluated

end BeamcProofs.Opt.FullPassSound.Fold
