import BeamcProofs.Opt.FullPassSound.Fold.CheckedWrites
import BeamcProofs.Opt.FullPassSound.Fold.LiteralFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Spec FullSsa Extracted
open CoreToFullSsa (slot)
open FactsCheckProofs (InstrOK getP)
open FactsProofs (gamma)

/-- When the extracted transfer writes a single fact, the accepting
checker proves that the claim covers the actual destination value. -/
theorem checked_singleton_result {core : ssa.SsaProgram} {facts : opt.facts.Facts}
    {fi : Usize} {opcode : ssa.SsaInstr} {dst : ssa.ValId}
    {output : FullVal} {table : alloc.vec.Vec witness.ValFact}
    (checked : InstrOK core fi.val opcode facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (tableAt : facts.vals.val[fi.val]? = some table)
    (defines : opt.ir.instr_defs opcode (alloc.vec.Vec.new ssa.ValId) =
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst)
    (inferred : ∀ {f : ssa.SsaFunction} {outputs : alloc.vec.Vec witness.ValFact},
      core.functions.val[fi.val]? = some f →
      opt.facts.transfer f core.literals.deref opcode table.deref facts.rets.deref
        (alloc.vec.Vec.new witness.ValFact) = ok outputs →
      ∃ fact, alloc.vec.Vec.push (alloc.vec.Vec.new witness.ValFact) fact = ok outputs ∧
        gamma fact (factValue output)) :
    gamma (getP table.val dst) (factValue output) := by
  have inspected := checked
  obtain ⟨f, actual, outputs, destinations, functionAt, atRow, transfer, definitions, _, _⟩ := inspected
  cases Option.some.inj (atRow.symm.trans tableAt)
  have pushDef := defines ▸ definitions
  have destination : destinations.val[0]? = some dst := by
    rw [push_ok _ _ _ pushDef]
    rfl
  obtain ⟨fact, pushed, validFact⟩ := inferred functionAt transfer
  have valid : TransferFacts (fun _ _ value => value = output) fi destinations outputs := by
    refine singleton_transfer_facts (realized := fun _ _ value => value = output) (fi := fi)
      pushDef pushed ?_
    intro v observed
    change v = output at observed
    rw [observed]
    exact validFact
  exact checked_written_value checked accepted functionAt tableAt definitions transfer destination valid

/-- The actual decoded ConstSmall writes the value paired with its
production singleton fact. -/
theorem checked_small_result {core : ssa.SsaProgram} {facts : opt.facts.Facts}
    {fi : Usize} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {dst : ssa.ValId} {n : I64}
    {runtime : Runtime World} {caller : Nat} {process after : Process World} {trace : Trace}
    {reg : FullMachine.RegFile} {body : PrimBlock} {args : List FullVal}
    {value : FullVal} {table : alloc.vec.Vec witness.ValFact}
    (checked : InstrOK core fi.val (.ConstSmall dst n) facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (tableAt : facts.vals.val[fi.val]? = some table)
    (typed : f.val_types.val[dst.val]? = some .Term ∨ f.val_types.val[dst.val]? = some .I64)
    (compiled : CoreToFullSsa.instr f base entry (.ConstSmall dst n) link = some (.prim body))
    (reads : body.args.mapM (Operand.read reg) = some args)
    (evaluated : body.op.eval runtime caller process args = .values [value] after trace) :
    gamma (getP table.val dst) (factValue value) := by
  obtain ⟨constant, shape, fact⟩ := const_small_fact typed compiled
  have bodyEq := Block.prim.inj shape
  subst body
  have argsEq : args = [constant] := by simpa [Operand.read] using reads.symm
  subst args
  have valueEq := (List.cons.inj (PrimOutcome.values.inj evaluated).1).1
  subst value
  exact checked_singleton_result checked accepted tableAt rfl (fun _ transfer => ⟨_, transfer, fact⟩)

/-- An actual constant atom or nil has the exact constant fact inferred
by the extracted instruction transfer. -/
theorem checked_atom_result {core : ssa.SsaProgram} {facts : opt.facts.Facts}
    {fi : Usize} {dst : ssa.ValId} {atom : U32} {table : alloc.vec.Vec witness.ValFact}
    (checked : InstrOK core fi.val (.ConstAtom dst atom) facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (tableAt : facts.vals.val[fi.val]? = some table) :
    gamma (getP table.val dst) (factValue (.atom atom.val)) :=
  checked_singleton_result checked accepted tableAt rfl (fun _ transfer => ⟨_, transfer, rfl⟩)

theorem checked_nil_result {core : ssa.SsaProgram} {facts : opt.facts.Facts}
    {fi : Usize} {dst : ssa.ValId} {table : alloc.vec.Vec witness.ValFact}
    (checked : InstrOK core fi.val (.ConstNil dst) facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (tableAt : facts.vals.val[fi.val]? = some table) :
    gamma (getP table.val dst) (factValue .nil) :=
  checked_singleton_result checked accepted tableAt rfl (fun _ transfer => ⟨_, transfer, trivial⟩)

/-- Resolve the literal arena entry used by the actual instruction, then
apply the production transfer to the decoded value. -/
theorem checked_literal_result {core : ssa.SsaProgram} {facts : opt.facts.Facts}
    {fi : Usize} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst : ssa.ValId} {literal : U32} {runtime : Runtime World} {caller : Nat}
    {process after : Process World} {trace : Trace} {reg : FullMachine.RegFile}
    {body : PrimBlock} {args : List FullVal} {value : FullVal} {table : alloc.vec.Vec witness.ValFact}
    (checked : InstrOK core fi.val (.ConstLiteral dst literal) facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (tableAt : facts.vals.val[fi.val]? = some table)
    (compiled : CoreToFullSsa.instr f base entry (.ConstLiteral dst literal)
      (CoreToFullSsa.programLink core) = some (.prim body))
    (fits : ∀ (id : Nat) (elements : alloc.vec.Vec U32), core.literals.val[id]? = some (.Tuple elements) → elements.val.length < 2 ^ 32)
    (reads : body.args.mapM (Operand.read reg) = some args)
    (evaluated : body.op.eval runtime caller process args = .values [value] after trace) :
    gamma (getP table.val dst) (factValue value) := by
  obtain ⟨constant, found, shape⟩ := CoreToFullSsa.instr_literal_resolved compiled
  have bodyEq : body = ⟨.move, [.constant constant], [slot entry dst], none⟩ := Block.prim.inj shape
  subst body
  have argsEq : args = [constant] := by simpa [Operand.read] using reads.symm
  subst args
  have valueEq := (List.cons.inj (PrimOutcome.values.inj evaluated).1).1
  subst value
  refine checked_singleton_result checked accepted tableAt rfl ?_
  intro fn outputs atFn transfer
  simp only [opt.facts.transfer, bind_eq_ok] at transfer
  obtain ⟨fact, inferred, pushed⟩ := transfer
  exact ⟨fact, pushed, (reference_literal_fact found inferred (fun elements read => fits _ elements read)).1⟩

/-- Both decoded representations of a floating constant carry the same
production Float fact. -/
theorem checked_float_constant_result {core : ssa.SsaProgram} {facts : opt.facts.Facts}
    {fi : Usize} {dst : ssa.ValId} {bits : U64} {table : alloc.vec.Vec witness.ValFact}
    {value : FullVal} (checked : InstrOK core fi.val (.ConstFloatBits dst bits) facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (tableAt : facts.vals.val[fi.val]? = some table)
    (decoded : factValue value = .float) :
    gamma (getP table.val dst) (factValue value) :=
  checked_singleton_result checked accepted tableAt rfl (fun _ transfer => ⟨_, transfer, by
    rw [decoded]
    trivial⟩)

/-- The checked tuple claim uses the number of operands actually read. -/
theorem checked_tuple_result {core : ssa.SsaProgram} {facts : opt.facts.Facts}
    {fi : Usize} {dst : ssa.ValId} {operands : alloc.vec.Vec ssa.ValId} {stack : Bool}
    {values : List FullVal} {table : alloc.vec.Vec witness.ValFact}
    (checked : InstrOK core fi.val (.MakeTuple dst operands stack) facts)
    (accepted : opt.util.BitSet.contains facts.accepted fi = ok true)
    (tableAt : facts.vals.val[fi.val]? = some table)
    (width : values.length = operands.val.length)
    (fits : operands.val.length < 2 ^ 32) :
    gamma (getP table.val dst) (factValue (.tuple values)) := by
  refine checked_singleton_result checked accepted tableAt rfl ?_
  intro f outputs _ transfer
  have pushed : alloc.vec.Vec.push (alloc.vec.Vec.new witness.ValFact)
      (.Tuple (UScalar.cast .U32 operands.len)) = ok outputs := by
    simpa only [opt.facts.transfer, lift, bind_ok] using transfer
  refine ⟨_, pushed, ?_⟩
  change values.length = (UScalar.cast .U32 operands.len).val
  rw [width]
  symm
  exact InterfProofs.cast_u32 operands.len (by
    change operands.val.length ≤ U32.max
    scalar_tac)

end BeamcProofs.Opt.FullPassSound.Fold
