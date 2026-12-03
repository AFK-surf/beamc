import BeamcProofs.Opt.FullPassSound.Fold.CheckedConstantWrites
import BeamcProofs.Opt.FullPassSound.Fold.CheckedPrimitiveCommit

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand slot)
open FactsCheckProofs (getP InstrOK)
open FactsProofs (gamma)

inductive CheckedConstantOpcode (f : ssa.SsaFunction) : ssa.ValId → ssa.SsaInstr → Prop where
  | small {dst n} : (f.val_types.val[dst.val]? = some .Term ∨ f.val_types.val[dst.val]? = some .I64) →
      CheckedConstantOpcode f dst (.ConstSmall dst n)
  | atom (dst atom : U32) : CheckedConstantOpcode f dst (.ConstAtom dst atom)
  | nil (dst : ssa.ValId) : CheckedConstantOpcode f dst (.ConstNil dst)
  | literal (dst : ssa.ValId) (id : U32) : CheckedConstantOpcode f dst (.ConstLiteral dst id)
  | float (dst : ssa.ValId) (bits : U64) : CheckedConstantOpcode f dst (.ConstFloatBits dst bits)
  | tuple {dst operands stack} : operands.val.length < 2 ^ 32 →
      CheckedConstantOpcode f dst (.MakeTuple dst operands stack)

private theorem eval_move_values {reg : RegFile} {args results : List FullVal} {constant : FullVal}
    {runtime : Runtime World} {caller : Nat} {process next : Process World} {trace : Trace}
    (reads : [Operand.constant constant].mapM (Operand.read reg) = some args)
    (evaluated : Prim.eval runtime caller process .move args = .values results next trace) :
    results = [constant] := by
  have equality : args = [constant] := by simpa [Operand.read] using reads.symm
  subst args
  exact (PrimOutcome.values.inj evaluated).1.symm

/-- Constant instructions and tuple construction have a checked singleton
result on their actual successful continuation. -/
theorem checked_constant_result {core : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {opcode : ssa.SsaInstr}
    {dst : ssa.ValId} {body : PrimBlock} {table : alloc.vec.Vec witness.ValFact}
    {runtime : Runtime World} {caller : Nat} {process next : Process World} {trace : Trace}
    {args results : List FullVal} {regs : RegFile}
    (constant : CheckedConstantOpcode f dst opcode)
    (compiled : CoreToFullSsa.instr f base entry opcode (CoreToFullSsa.programLink core) = some (.prim body))
    (checked : InstrOK core fi.val opcode facts) (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (tableAt : facts.vals.val[fi.val]? = some table)
    (literalFits : ∀ (id : Nat) (elements : alloc.vec.Vec U32), core.literals.val[id]? = some (.Tuple elements) → elements.val.length < 2 ^ 32)
    (reads : body.args.mapM (Operand.read regs) = some args)
    (evaluated : body.op.eval runtime caller process args = .values results next trace) :
    ∃ value, results = [value] ∧ gamma (getP table.val dst) (factValue value) := by
  cases constant with
  | @small n typed =>
    obtain ⟨value, shape, _⟩ := const_small_fact typed compiled
    have shapeEq := Block.prim.inj shape
    have exactResult := eval_move_values (shapeEq ▸ reads) (shapeEq ▸ evaluated)
    exact ⟨value, exactResult, checked_small_result checked accepted tableAt typed compiled reads (exactResult ▸ evaluated)⟩
  | atom atom =>
    cases Option.some.inj compiled
    exact ⟨.atom atom.val, eval_move_values reads evaluated, checked_atom_result checked accepted tableAt⟩
  | nil =>
    cases Option.some.inj compiled
    exact ⟨.nil, eval_move_values reads evaluated, checked_nil_result checked accepted tableAt⟩
  | literal lit =>
    obtain ⟨value, _, shape⟩ := CoreToFullSsa.instr_literal_resolved compiled
    have shapeEq : body = ⟨.move, [.constant value], [slot entry dst], none⟩ := Block.prim.inj shape
    have exactResult := eval_move_values (shapeEq ▸ reads) (shapeEq ▸ evaluated)
    exact ⟨value, exactResult,
      checked_literal_result checked accepted tableAt compiled literalFits reads (exactResult ▸ evaluated)⟩
  | float bits =>
    change (match f.val_types.val[dst.val]? with
      | some .Term => some (Block.prim ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))], [slot entry dst], none⟩)
      | some .F64 => some (Block.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))], [slot entry dst], none⟩)
      | _ => none) = _ at compiled
    split at compiled
    · cases Option.some.inj compiled
      exact ⟨_, eval_move_values reads evaluated, checked_float_constant_result checked accepted tableAt rfl⟩
    · cases Option.some.inj compiled
      exact ⟨_, eval_move_values reads evaluated, checked_float_constant_result checked accepted tableAt rfl⟩
    · cases compiled
  | @tuple operands stack fits =>
    cases Option.some.inj compiled
    have valuesEq : results = [.tuple args] := (PrimOutcome.values.inj evaluated).1.symm
    have width := (List.mapM_eq_some_iff_forall₂.mp reads).length_eq
    rw [List.length_map] at width
    exact ⟨.tuple args, valuesEq, checked_tuple_result checked accepted tableAt width.symm fits⟩

theorem ScopedFacts.commit_constant
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {fi : Usize}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {opcode : ssa.SsaInstr} {body : PrimBlock} {table : alloc.vec.Vec witness.ValFact} {dst : ssa.ValId}
    {runtime : Runtime World} {before after : State World}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32) (rows : f.blocks.val.length ≤ 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (constant : CheckedConstantOpcode f dst opcode)
    (lowered : CoreToFullSsa.instr f base code.entry.params.val opcode code.link = some (.prim body))
    (link : code.link = CoreToFullSsa.programLink core)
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
    (tableAt : facts.vals.val[fi.val]? = some table)
    (literalFits : ∀ (id : Nat) (elements : alloc.vec.Vec U32), core.literals.val[id]? = some (.Tuple elements) → elements.val.length < 2 ^ 32) :
    ScopedFacts code table.deref after.frame.point.pc after.frame.regs := by
  refine known.commit_primitive verified fits rows found lowered current adjacent inModule edge transfer ?_
  intro args results process trace reads evaluated _ index id value destination written
  have singleDest : verifierDestinations opcode = [dst] := by cases constant <;> rfl
  rw [singleDest] at destination
  have contains := List.mem_of_getElem? destination
  have writesDst := List.mem_singleton.mp contains
  subst id
  have compiled := lowered
  rw [link] at compiled
  obtain ⟨actual, one, observed⟩ := checked_constant_result constant compiled checked accepted tableAt
    literalFits reads evaluated
  rw [one] at written
  have equal := List.mem_singleton.mp (List.mem_of_getElem? written)
  rw [FactsCheckProofs.deref_val, equal]
  exact observed

end BeamcProofs.Opt.FullPassSound.Fold
