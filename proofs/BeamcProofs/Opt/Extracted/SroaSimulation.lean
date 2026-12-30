import BeamcProofs.Opt.Extracted.SpecretSimulation

namespace BeamcProofs.Opt.Extracted.Sroa

open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation LiftCfgSimulation

variable {World : Type}

/-- The wrapper reconstructs exactly the ordered results of the worker. -/
theorem reconstruct_tuple (runtime : Runtime World) (caller : Nat) (p : Process World) (elements : List FullVal) :
    Prim.eval runtime caller p .makeTuple elements = .values [.tuple elements] p := rfl

/-- Direct selection of an element agrees with the primitive projection
from a tuple made from the same result vector. -/
theorem project_tuple (runtime : Runtime World) (caller : Nat) (p : Process World)
    {elements : List FullVal} {index : Nat} {value : FullVal} (indexed : elements[index]? = some value) :
    Prim.eval runtime caller p (.tupleGet index) [.tuple elements] = .values [value] p := by
  change (match elements[index]? with
    | some selected => PrimOutcome.values [selected] p []
    | none => .malformed) = _
  rw [indexed]

/-- After the real FullSsa multi-result return, the projected value is in
the corresponding caller slot. The writes respect their original order. -/
theorem returned_slot {slots : List Nat} {elements : List FullVal} {prior result : RegFile}
    {index slot : Nat} {value : FullVal}
    (write : prior.writeMany slots elements = some result) (unique : slots.Nodup)
    (slotAt : slots[index]? = some slot) (valueAt : elements[index]? = some value) : result slot = some value := by
  apply writeMany_read_result write unique
  obtain ⟨slotBound, slotAt⟩ := List.getElem?_eq_some_iff.mp slotAt
  obtain ⟨valueBound, valueAt⟩ := List.getElem?_eq_some_iff.mp valueAt
  have bound : index < (slots.zip elements).length := by simp [slotBound, valueBound]
  have pair : (slots.zip elements)[index]? = some (slot, value) := by
    rw [List.getElem?_eq_getElem bound, List.getElem_zip, slotAt, valueAt]
  exact List.mem_of_getElem? pair

/-- The real `retMany` transition writes every element to a saved result
slot. A wrapper subsequently receives exactly the same vector. -/
theorem worker_returns {runtime : Runtime World} {program : Program} {state : State World}
    {operands : List Operand} {values : List FullVal} {caller : Continuation} {rest : List Continuation}
    {registers : RegFile}
    (code : CoreToFullSsa.codeAt program state = some (.control (.retMany operands)))
    (read : operands.mapM (Operand.read state.frame.regs) = some values)
    (stack : state.stack = caller :: rest)
    (write : caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) values = some registers) :
    Specret.ReplayStep runtime program state ⟨{ caller.frame with regs := registers }, rest, state.process⟩ := by
  exact Specret.ReplayStep.control (control_return_step runtime program state code read stack write) rfl

/-- An actual source `TupleGet` reads the value already present in the
specialized caller's result register, without an observable event. -/
theorem projection_step {runtime : Runtime World} {source : Program} {s t : State World}
    {tupleInput : Operand} {elements : List FullVal} {index dst slot : Nat} {value : FullVal}
    (code : CoreToFullSsa.codeAt source s = some (.prim ⟨.tupleGet index, [tupleInput], [dst], none⟩))
    (tupleRead : tupleInput.read s.frame.regs = some (.tuple elements))
    (element : elements[index]? = some value) (targetValue : t.frame.regs slot = some value) :
    let next := s.advance.withRegs (s.frame.regs.write dst value)
    step runtime source s = .next [] next ∧ next.frame.regs dst = t.frame.regs slot := by
  dsimp only
  constructor
  · change (match CoreToFullSsa.codeAt source s with
      | none => TracedStep.stuck | some block => exec runtime source s block) = _
    rw [code]
    have reads : [tupleInput].mapM (Operand.read s.frame.regs) = some [.tuple elements] := by simp [tupleRead]
    simp only [exec, execPrim, reads, project_tuple runtime s.currentModule s.process element]
    rfl
  · change s.frame.regs.write dst value dst = t.frame.regs slot
    simp [RegFile.write, targetValue]

/-- The retained wrapper's `MakeTuple` runs on the ordered multi-value
return and produces the same boxed tuple as the original body. -/
theorem reconstruction_step {runtime : Runtime World} {program : Program} {state : State World}
    {operands : List Operand} {elements : List FullVal} {dst : Nat}
    (code : CoreToFullSsa.codeAt program state = some (.prim ⟨.makeTuple, operands, [dst], none⟩))
    (read : operands.mapM (Operand.read state.frame.regs) = some elements) :
    let next := state.advance.withRegs (state.frame.regs.write dst (.tuple elements))
    Specret.ReplayStep runtime program state next ∧ next.frame.regs dst = some (.tuple elements) := by
  refine ⟨Specret.ReplayStep.primitive code read (reconstruct_tuple runtime _ _ elements) rfl, ?_⟩
  change state.frame.regs.write dst (.tuple elements) dst = _
  simp [RegFile.write]

end BeamcProofs.Opt.Extracted.Sroa
