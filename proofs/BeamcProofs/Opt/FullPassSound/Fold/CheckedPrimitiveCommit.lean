import BeamcProofs.Opt.FullPassSound.Fold.CheckedResume

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc slot operand)
open Licm (SourcePoint)

/-- The verifier's unique-definition check applies to every individual
instruction's destination list, including multiple worker results. -/
theorem checked_destinations_unique {f : ssa.SsaFunction} {row column : Nat}
    {block : ssa.SsaBlock} {opcode : ssa.SsaInstr}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block) (atOp : block.instrs.val[column]? = some opcode) :
    (verifierDestinations opcode).Nodup := by
  have globalUnique := verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits
  have blockUnique := (List.nodup_flatMap.mp globalUnique).1 block (List.mem_of_getElem? atRow)
  have instructions := (List.nodup_append.mp blockUnique).2.1
  exact (List.nodup_flatMap.mp instructions).1 opcode (List.mem_of_getElem? atOp)

/-- A successful primitive continuation binds exactly the vector returned
by its evaluator. Explicit failure edges cannot reach this continuation. -/
private theorem sequential_primitive_bind
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : SourcePoint f}
    {opcode : ssa.SsaInstr} {body : PrimBlock}
    {runtime : Runtime World} {before after : State World} {trace : Trace}
    (found : site.block.instrs.val[site.column]? = some opcode)
    (lowered : CoreToFullSsa.instr f base code.entry.params.val opcode code.link = some (.prim body))
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (handlers : before.frame.handlers = []) (stack : after.stack = before.stack)
    (takes : execPrim runtime before body = .next trace after) :
    ∃ args results process,
      body.args.mapM (Operand.read before.frame.regs) = some args ∧
      body.op.eval runtime before.currentModule before.process args = .values results process trace ∧
      before.frame.regs.writeMany body.replacements results = some after.frame.regs := by
  cases observed : body.args.mapM (Operand.read before.frame.regs) with
  | none => simp [execPrim, observed] at takes
  | some args =>
    cases evaluated : body.op.eval runtime before.currentModule before.process args with
    | malformed => simp [execPrim, observed, evaluated] at takes
    | values results process emitted =>
      simp only [execPrim, observed, evaluated, Sim.BeamToSsa.FullTrace.bindResults_simulates] at takes
      cases write : before.frame.regs.writeMany body.replacements results with
      | none => simp [write] at takes
      | some regs =>
        simp only [write, TracedStep.next.injEq] at takes
        obtain ⟨rfl, rfl⟩ := takes
        exact ⟨args, results, process, rfl, evaluated, write⟩
    | failed exception process emitted =>
      cases fail : body.failBlock with
      | some target =>
        have exit := (execPrim_sideExit_effect runtime before body observed evaluated fail takes).1
        obtain ⟨destination, valid, atEntry⟩ := reference_failure_is_entry lowered fail
        have inside := (List.getElem?_eq_some_iff.mp found).1
        let normal : SourcePoint f := ⟨site.row, site.block, site.atRow, site.column + 1, inside⟩
        let failed : SourcePoint f := ⟨destination, f.blocks.val[destination.val],
          List.getElem?_eq_getElem valid, 0, Nat.zero_le _⟩
        have equal : normal.pc base = failed.pc base := by
          simp only [SourcePoint.pc, normal, failed, Nat.add_zero]
          rw [← Nat.add_assoc]
          exact adjacent.symm.trans (exit.trans atEntry)
        have column := congrArg SourcePoint.column (SourcePoint.pc_injective equal)
        change site.column + 1 = 0 at column
        omega
      | none =>
        let raised : State World := {before with process}
        have result : (raised.raise exception).prepend emitted = .next trace after := by
          simpa only [execPrim, observed, evaluated, fail] using takes
        cases raisedStep : raised.raise exception with
        | stuck | done | blocked => simp [raisedStep, TracedStep.prepend] at result
        | next details resumed =>
          simp only [raisedStep, TracedStep.prepend, TracedStep.next.injEq] at result
          obtain ⟨_, rfl⟩ := result
          obtain ⟨handler, inFrame, _, _⟩ := raise_local_effect raised exception raisedStep stack
          change handler ∈ before.frame.handlers at inFrame
          simp [handlers] at inFrame

private theorem written_result_arity {before after : RegFile} {slots : List Nat} {results : List FullVal}
    (written : before.writeMany slots results = some after) : slots.length = results.length := by
  induction slots generalizing before results with
  | nil => cases results <;> first | rfl | cases written
  | cons dst rest ih =>
    cases results with
    | nil => cases written
    | cons value tail => exact congrArg (· + 1) (ih written)

/-- Transfer a validated primitive's actual writes and carry forward the
other initialized in-scope registers. -/
theorem ScopedValues.commit_primitive
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : SourcePoint f}
    {opcode : ssa.SsaInstr} {body : PrimBlock} {predicate : ssa.ValId → FullVal → Prop}
    {runtime : Runtime World} {before after : State World}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32) (rows : f.blocks.val.length ≤ 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (lowered : CoreToFullSsa.instr f base code.entry.params.val opcode code.link = some (.prim body))
    (current : before.frame.point.pc = site.pc base)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (inModule : before.currentModule = f.mod_atom.val)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (known : ScopedValues code predicate before.frame.point.pc before.frame.regs)
    (outcomes : ∀ {args results : List FullVal} {process : Process World} {trace : Trace},
      body.args.mapM (Operand.read before.frame.regs) = some args →
      body.op.eval runtime before.currentModule before.process args = .values results process trace →
      body.replacements.length = results.length →
        ∀ {index : Nat} {id : ssa.ValId} {value : FullVal},
          (verifierDestinations opcode)[index]? = some id → results[index]? = some value →
          predicate id value) :
    ScopedValues code predicate after.frame.point.pc after.frame.regs := by
  obtain ⟨actual, loaded, translated⟩ := code.instruction_at site.atRow found
  cases Option.some.inj (translated.symm.trans lowered)
  have atBlock : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.prim body) := by
    rw [inModule, current]
    exact loaded
  obtain ⟨trace, handlers, localStep⟩ := transfer.primitive atBlock
  obtain ⟨takes, _, stack, _⟩ := scopedStep_next.mp localStep
  rw [FullSsa.step, atBlock] at takes
  obtain ⟨args, results, process, reads, evaluated, write⟩ :=
    sequential_primitive_bind found lowered adjacent handlers stack.symm takes
  have edgeAt := edge
  rw [current, adjacent] at edgeAt
  have slots := code.primitive_edge_commits site.atRow found loaded lowered edgeAt
  have arity := written_result_arity write
  rw [← slots] at write
  exact fun {_ _} scope read => known.commit rows found rfl adjacent
    (checked_destinations_unique verified fits site.atRow found) edge write
    (fun {index id value} destination result => outcomes reads evaluated arity destination result) scope read

theorem ScopedFacts.commit_primitive
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : SourcePoint f}
    {opcode : ssa.SsaInstr} {body : PrimBlock} {table : Slice witness.ValFact}
    {runtime : Runtime World} {before after : State World}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32) (rows : f.blocks.val.length ≤ 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (lowered : CoreToFullSsa.instr f base code.entry.params.val opcode code.link = some (.prim body))
    (current : before.frame.point.pc = site.pc base)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (inModule : before.currentModule = f.mod_atom.val)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (known : ScopedFacts code table before.frame.point.pc before.frame.regs)
    (outcomes : ∀ {args results : List FullVal} {process : Process World} {trace : Trace},
      body.args.mapM (Operand.read before.frame.regs) = some args →
      body.op.eval runtime before.currentModule before.process args = .values results process trace →
      body.replacements.length = results.length →
        ∀ {index : Nat} {id : ssa.ValId} {value : FullVal},
          (verifierDestinations opcode)[index]? = some id → results[index]? = some value →
          FactsProofs.gamma (FactsCheckProofs.getP table.val id) (factValue value)) :
    ScopedFacts code table after.frame.point.pc after.frame.regs :=
  ScopedValues.commit_primitive verified fits rows found lowered current adjacent inModule edge transfer known outcomes

end BeamcProofs.Opt.FullPassSound.Fold
