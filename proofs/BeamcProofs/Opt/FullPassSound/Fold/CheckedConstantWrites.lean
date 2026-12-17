import BeamcProofs.Opt.FullPassSound.Fold.CheckedWrites
import BeamcProofs.Opt.FullPassSound.Fold.LiteralFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Spec FullSsa Extracted
open CoreToFullSsa (slot)
open FactsCheckProofs (getP)
open FactsProofs (gamma)

/-- When the extracted transfer writes a single fact, the accepting
checker proves that the claim covers the actual destination value. -/
theorem checked_singleton_result {f : ssa.SsaFunction} {literals : Slice ssa.LitNode} {returns : Slice (alloc.vec.Vec witness.ValFact)}
    {opcode : ssa.SsaInstr} {dst : ssa.ValId}
    {output : FullVal} {table : alloc.vec.Vec witness.ValFact}
    (checked : LocalDefinitionFacts f literals table.deref returns opcode)
    (defines : opt.ir.instr_defs opcode (alloc.vec.Vec.new ssa.ValId) =
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst)
    (inferred : ∀ {outputs : alloc.vec.Vec witness.ValFact},
      opt.facts.transfer f literals opcode table.deref returns
        (alloc.vec.Vec.new witness.ValFact) = ok outputs →
      ∃ fact, alloc.vec.Vec.push (alloc.vec.Vec.new witness.ValFact) fact = ok outputs ∧
        gamma fact (factValue output)) :
    gamma (getP table.val dst) (factValue output) := by
  have inspected := checked
  obtain ⟨outputs, destinations, transfer, definitions, _⟩ := inspected
  have pushDef := defines ▸ definitions
  have destination : destinations.val[0]? = some dst := by
    rw [push_ok _ _ _ pushDef]
    rfl
  obtain ⟨fact, pushed, validFact⟩ := inferred transfer
  have valid : TransferFacts (fun _ _ value => value = output) 0#usize destinations outputs := by
    refine singleton_transfer_facts (realized := fun _ _ value => value = output) (fi := 0#usize)
      pushDef pushed ?_
    intro v observed
    change v = output at observed
    rw [observed]
    exact validFact
  exact checked_written_value checked definitions transfer destination valid

/-- The actual decoded ConstSmall writes the value paired with its
production singleton fact. -/
theorem checked_small_result {literals : Slice ssa.LitNode} {returns : Slice (alloc.vec.Vec witness.ValFact)}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {dst : ssa.ValId} {n : I64}
    {runtime : Runtime World} {caller : Nat} {process after : Process World} {trace : Trace}
    {reg : FullMachine.RegFile} {body : PrimBlock} {args : List FullVal}
    {value : FullVal} {table : alloc.vec.Vec witness.ValFact}
    (checked : LocalDefinitionFacts f literals table.deref returns (.ConstSmall dst n))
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
  exact checked_singleton_result checked rfl (fun transfer => ⟨_, transfer, fact⟩)

/-- An actual constant atom or nil has the exact constant fact inferred
by the extracted instruction transfer. -/
theorem checked_atom_result {f : ssa.SsaFunction} {literals : Slice ssa.LitNode} {returns : Slice (alloc.vec.Vec witness.ValFact)}
    {dst : ssa.ValId} {atom : U32} {table : alloc.vec.Vec witness.ValFact}
    (checked : LocalDefinitionFacts f literals table.deref returns (.ConstAtom dst atom))
    :
    gamma (getP table.val dst) (factValue (.atom atom.val)) :=
  checked_singleton_result checked rfl (fun transfer => ⟨_, transfer, rfl⟩)

theorem checked_nil_result {f : ssa.SsaFunction} {literals : Slice ssa.LitNode} {returns : Slice (alloc.vec.Vec witness.ValFact)}
    {dst : ssa.ValId} {table : alloc.vec.Vec witness.ValFact}
    (checked : LocalDefinitionFacts f literals table.deref returns (.ConstNil dst))
    :
    gamma (getP table.val dst) (factValue .nil) :=
  checked_singleton_result checked rfl (fun transfer => ⟨_, transfer, trivial⟩)

/-- Resolve the literal arena entry used by the actual instruction, then
apply the production transfer to the decoded value. -/
theorem checked_literal_result {core : ssa.SsaProgram} {returns : Slice (alloc.vec.Vec witness.ValFact)}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst : ssa.ValId} {literal : U32} {runtime : Runtime World} {caller : Nat}
    {process after : Process World} {trace : Trace} {reg : FullMachine.RegFile}
    {body : PrimBlock} {args : List FullVal} {value : FullVal} {table : alloc.vec.Vec witness.ValFact}
    (checked : LocalDefinitionFacts f core.literals.deref table.deref returns (.ConstLiteral dst literal))
    (compiled : CoreToFullSsa.instr f base entry (.ConstLiteral dst literal)
      (CoreToFullSsa.programLink (funIndex := none) core) = some (.prim body))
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
  refine checked_singleton_result checked rfl ?_
  intro outputs transfer
  simp only [opt.facts.transfer, bind_eq_ok] at transfer
  obtain ⟨fact, inferred, pushed⟩ := transfer
  exact ⟨fact, pushed, (reference_literal_fact found inferred (fun elements read => fits _ elements read)).1⟩

/-- Both decoded representations of a floating constant carry the same
production Float fact. -/
theorem checked_float_constant_result {f : ssa.SsaFunction} {literals : Slice ssa.LitNode} {returns : Slice (alloc.vec.Vec witness.ValFact)}
    {dst : ssa.ValId} {bits : U64} {table : alloc.vec.Vec witness.ValFact}
    {value : FullVal} (checked : LocalDefinitionFacts f literals table.deref returns (.ConstFloatBits dst bits))
    (decoded : factValue value = .float) :
    gamma (getP table.val dst) (factValue value) :=
  checked_singleton_result checked rfl (fun transfer => ⟨_, transfer, by
    rw [decoded]
    trivial⟩)

/-- The checked tuple claim uses the number of operands actually read. -/
theorem checked_tuple_result {f : ssa.SsaFunction} {literals : Slice ssa.LitNode} {returns : Slice (alloc.vec.Vec witness.ValFact)}
    {dst : ssa.ValId} {operands : alloc.vec.Vec ssa.ValId} {stack : Bool}
    {values : List FullVal} {table : alloc.vec.Vec witness.ValFact}
    (checked : LocalDefinitionFacts f literals table.deref returns (.MakeTuple dst operands stack))
    (width : values.length = operands.val.length)
    (fits : operands.val.length < 2 ^ 32) :
    gamma (getP table.val dst) (factValue (.tuple values)) := by
  refine checked_singleton_result checked rfl ?_
  intro outputs transfer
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
