import BeamcProofs.Opt.FullPassSound.Fold.ReferenceFacts
import BeamcProofs.Opt.FullPassSound.Fold.InstructionExecution

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot singletonValue)
open FactsProofs (gamma)

variable {program : Program} {f : ssa.SsaFunction} {base row column : Nat}
  {code : ReferenceFunctionCode program f base} {runtime : Runtime World} {fi : Usize}
  {block : ssa.SsaBlock} {instruction : ssa.SsaInstr} {body : PrimBlock} {dst : ssa.ValId}
  {facts : opt.facts.Facts} {table : alloc.vec.Vec witness.ValFact} {fact : witness.ValFact}
  {state : State World} {initial : Process World} {entry args : List FullVal}
  {value : FullVal} {process : Process World} {trace : Trace}

private theorem definition_dominates_itself {edge : Nat → Nat → Prop} (start writer : Nat) :
    DominatesFrom edge start writer writer := by
  by_cases same : writer = start
  · exact .inl same
  · refine .inr ?_
    intro bypass
    cases bypass with
    | refl => exact same rfl
    | tail prior last => exact last.2 rfl

/-- At the successful continuation of an actual instruction, the written
value is in scope and its final production value fact applies. -/
theorem reference_fold_result_fact
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? = some instruction)
    (located : state.frame.point.pc = blockPc f base row + column)
    (compiled : CoreToFullSsa.instr f base code.entry.params.val instruction code.link = some (.prim body))
    (writes : dst ∈ verifierDestinations instruction)
    (output : body.replacements = [slot code.entry.params.val dst])
    (reachable : ProgramReachable runtime program state)
    (history : ReachableReferenceRun code.cfg runtime program initial entry state.stack state)
    (empty : state.frame.handlers = [])
    (reads : body.args.mapM (Operand.read state.frame.regs) = some args)
    (evaluates : body.op.eval runtime state.currentModule state.process args = .values [value] process trace)
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (stored : facts.vals.val[fi.val]? = some table)
    (found : opt.facts.get table.deref dst = ok fact) :
    gamma fact (factValue value) := by
  let next : State World := ({state with process}).advance.withRegs
    (state.frame.regs.write (slot code.entry.params.val dst) value)
  obtain ⟨actual, loaded, translation⟩ := code.instruction_at atRow atInstruction
  have loadedHere : (program.blocks state.currentModule)[state.frame.point.pc]? = some (.prim body) := by
    rw [history.run.functionRun.inModule, located]
    exact loaded.trans (congrArg some (Option.some.inj (translation.symm.trans compiled)))
  have stepAt : step runtime program state = .next trace next := by
    rw [step, loadedHere]
    simp only [exec, execPrim, reads, evaluates, bindResults, output]
    rfl
  have localStep : ssaLocalStep runtime program state = .next trace next :=
    scopedStep_next.mpr ⟨stepAt, by simp only [ssaLocalPoint, loadedHere, Option.any_some]; rfl, rfl, rfl⟩
  have nextHistory := history.take_local code reachable empty localStep
  have position : next.frame.point.pc = blockPc f base row + (column + 1) := by
    change state.frame.point.pc + 1 = _
    rw [located, Nat.add_assoc]
  have scope : ReferenceValueInScope code dst next.frame.point.pc :=
    ⟨next.frame.point.pc, position.symm ▸ ReferenceWriteSite.instruction atRow atInstruction writes,
      definition_dominates_itself _ _⟩
  exact reference_slot_fact (initial := initial) (args := entry) known stored (reachable.next stepAt)
    nextHistory scope (by simp only [operand, Operand.read, next, State.withRegs, State.advance,
      State.atPc, RegFile.write, ite_true]) found

/-- The fact accessor reads the function's actual table, and the verifier
puts every operand of the current instruction in scope in that table. -/
theorem reference_fold_operand_fact {input : FullVal} {id : ssa.ValId}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? = some instruction)
    (located : state.frame.point.pc = blockPc f base row + column)
    (compiled : CoreToFullSsa.instr f base code.entry.params.val instruction code.link = some (.prim body))
    (reachable : ProgramReachable runtime program state)
    (history : ReachableReferenceRun code.cfg runtime program initial entry state.stack state)
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (used : operand code.entry.params.val id ∈ body.args)
    (found : opt.facts.Facts.val facts fi id = ok fact)
    (read : (operand code.entry.params.val id).read state.frame.regs = some input) :
    gamma fact (factValue input) := by
  unfold opt.facts.Facts.val at found
  rw [bind_eq_ok] at found
  obtain ⟨table, stored, readFact⟩ := found
  have scope := code.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits edgesFit atRow atInstruction compiled used
  exact reference_slot_fact (initial := initial) (args := entry)
    known (vector_index.mp stored) reachable history (located.symm ▸ scope) read readFact

/-- The linked replacement has identical register reads for arithmetic
that only changes its continuation or materializes its result. -/
theorem reference_fold_primitive_reads {layout : Nat → Nat}
    {source target : State World} {before after : PrimBlock}
    (registers : target.frame.regs = source.frame.regs)
    (moduleAtom : target.currentModule = source.currentModule)
    (process : target.process = source.process)
    (moved : rewriteBlock layout id (.prim before) = .prim after)
    (read : before.args.mapM (Operand.read source.frame.regs) = some args)
    (evaluates : before.op.eval runtime source.currentModule source.process args = .values [value] source.process []) :
    after.args.mapM (Operand.read target.frame.regs) = some args ∧
      after.op.eval runtime target.currentModule target.process args = .values [value] target.process [] := by
  cases Block.prim.inj moved
  simpa only [rewriteBlock, List.map_id, registers, moduleAtom, process] using And.intro read evaluates

end BeamcProofs.Opt.FullPassSound.Fold
