import BeamcProofs.Opt.FullPassSound.ReachingDefs
import BeamcProofs.Opt.FullPassSound.Gvn

namespace BeamcProofs.Opt.FullPassSound.Sroa

open Spec FullSsa FullMachine

/-- A redirected caller reads the same field from the worker's continuation
slot that it formerly read by projecting the returned tuple. -/
theorem worker_return_projection (runtime : Runtime World) (source callee : State World)
    (tupleSlot resultSlot index : Nat) (values : List FullVal)
    {saved : Continuation}
    (tupleRead : source.frame.regs tupleSlot = some (.tuple values))
    (fieldRead : values[index]? = some value)
    (paired : (resultSlot, value) ∈ (saved.workerDsts.getD [saved.dst]).zip values)
    (unique : (saved.workerDsts.getD [saved.dst]).Nodup)
    (stack : callee.stack = saved :: rest)
    (returned : returnValues callee values = .next trace resumed) :
    Prim.eval runtime source.currentModule source.process (.tupleGet index) [.tuple values] =
      .values [value] source.process [] ∧
    (Operand.param (tupleSlot + 1)).read source.frame.regs = some (.tuple values) ∧
    resumed.frame.regs resultSlot = some value := by
  refine ⟨by simp [Prim.eval, fieldRead], tupleRead, ?_⟩
  simp only [returnValues, stack] at returned
  cases write : saved.frame.regs.writeMany (saved.workerDsts.getD [saved.dst]) values with
  | none => simp [write] at returned
  | some regs =>
    simp only [write, TracedStep.next.injEq] at returned
    obtain ⟨_, rfl⟩ := returned
    exact writeMany_read_result write unique paired

private theorem read_return_slots (regs : RegFile) (slots : List Nat) (values : List FullVal)
    (length : slots.length = values.length)
    (registers : ∀ pair ∈ slots.zip values, regs pair.1 = some pair.2) :
    (slots.map (fun slot => Operand.param (slot + 1))).mapM (Operand.read regs) = some values := by
  induction slots generalizing values with
  | nil =>
    cases values <;> simp_all
  | cons slot slots ih =>
    cases values with
    | nil => simp at length
    | cons value values =>
      have head := registers (slot, value) (by simp)
      have tail := ih values (by simpa using length)
        (fun pair member => registers pair (by simp [member]))
      simp [List.mapM_cons, Operand.read, head, tail]

/-- A successful multi-result return with distinct destinations supplies
the wrapper's tuple elements in the original order. -/
theorem wrapper_reconstructs_return (runtime : Runtime World) (callee : State World)
    (values : List FullVal) (fieldSlots : List Nat) (tupleSlot : Nat) {saved : Continuation}
    (stack : callee.stack = saved :: rest)
    (destinations : saved.workerDsts = some fieldSlots)
    (unique : fieldSlots.Nodup) (length : fieldSlots.length = values.length)
    (returned : returnValues callee values = .next trace resumed) :
    execPrim runtime resumed
      ⟨.makeTuple, fieldSlots.map (fun slot => .param (slot + 1)), [tupleSlot], none⟩ =
      .next [] (resumed.advance.withRegs (resumed.frame.regs.write tupleSlot (.tuple values))) := by
  simp only [returnValues, stack, destinations, Option.getD_some] at returned
  cases write : saved.frame.regs.writeMany fieldSlots values with
  | none => simp [write] at returned
  | some regs =>
    simp only [write, TracedStep.next.injEq] at returned
    obtain ⟨_, rfl⟩ := returned
    have reads := read_return_slots regs fieldSlots values length
      (fun pair member => writeMany_read_result write unique member)
    simp only [execPrim, reads]
    rfl

/-- Reboxing at the original entry adds an internal heap-check event and
then builds the original tuple from the worker's returned fields. -/
theorem wrapper_heap_check (runtime : Runtime World) (state : State World) (words : Nat) :
    execPrim runtime state ⟨.gcSafepoint words, [], [], none⟩ =
      .next [.evGcSafepoint words] state.advance ∧
    eraseInternalEvents [.evGcSafepoint words] = [] :=
  ⟨rfl, rfl⟩

/-- Keep the original boxed function entry and rebuild its tuple after
the multi-result worker returns. Internal projected callers omit these blocks. -/
def boxedReturnWrapper (worker : Nat) (reps : List CallRep) (args : List Operand)
    (fieldSlots : List Nat) (tupleSlot : Nat) : List Block :=
  [.control (.callWorker worker reps args (.keepMany fieldSlots)),
   .prim ⟨.gcSafepoint (fieldSlots.length + 1), [], [], none⟩,
   .prim ⟨.makeTuple, fieldSlots.map fun slot => .param (slot + 1), [tupleSlot], none⟩,
   .control (.ret (.param (tupleSlot + 1)))]

private def code (body : Array Block) (callerEntry : Nat) : Program where
  blocks := fun modAtom => if modAtom = 0 then body else #[]
  exports := fun modAtom funAtom arity =>
    if modAtom = 0 ∧ arity = 0 then
      if funAtom = 1 then .function 0
      else if funAtom = 2 then .function callerEntry else .undefined
    else .undefined

private def seven (slot : Nat) : Block :=
  .prim ⟨.move, [.constant (.int 7)], [slot], none⟩

private def pair (elems : List Operand) : Block := .prim ⟨.makeTuple, elems, [2], none⟩

private def returnSlot (slot : Nat) : Block := .control (.ret (.param (slot + 1)))

private def source : Program :=
  code #[
    seven 0, seven 1, pair [.param 1, .param 2], returnSlot 2,
    .control (.callDirect 0 [] (.keep 0)), .prim ⟨.tupleGet 1, [.param 1], [1], none⟩,
    returnSlot 1] 4

private def afterGvn : Program :=
  Compaction.apply (fun modAtom pc => !(modAtom == 0 && pc == 1))
    (fun modAtom pc operand =>
      if modAtom = 0 ∧ pc = 2 then Gvn.substituteOperand 1 0 operand else operand)
    source

private def callPairWorker : Block :=
  .control (.callWorker 6 [] [] (.keepMany [0, 1]))

private def afterSroa : Program :=
  code ((boxedReturnWrapper 6 [] [] [0, 1] 2) ++
    [callPairWorker, returnSlot 1, seven 0, pair [.param 1, .param 1],
     .control (.retMany [.param 1, .param 1])]).toArray 4

private def runExport (runtime : Runtime World) (program : Program) (function fuel : Nat)
    (process : Process World) : Trace :=
  let call : ExportedCall := ⟨0, function, []⟩
  match call.entry program with
  | none => []
  | some entry =>
    let initial := State.initial entry { process with reds := 1 } []
    eraseInternalEvents (TracedStep.run (step runtime program) fuel initial).1

/-- GVN merges the constants in the returned tuple. SROA returns both fields
through a worker and reconstructs the tuple at the boxed entry after a heap check. -/
theorem gvn_sroa_boxed_export (runtime : Runtime World) (process : Process World) :
    let expected := [.evReturn (.tuple [.int 7, .int 7])]
    runExport runtime source 1 4 process = expected ∧
    runExport runtime afterGvn 1 3 process = expected ∧
    runExport runtime afterSroa 1 7 process = expected := by
  exact ⟨rfl, rfl, rfl⟩

/-- A direct caller uses only the second tuple field, so SROA redirects the
call to the worker and forwards the second return without a tuple projection. -/
theorem gvn_sroa_field_caller (runtime : Runtime World) (process : Process World) :
    let expected := [.evReturn (.int 7)]
    runExport runtime source 2 7 process = expected ∧
    runExport runtime afterGvn 2 6 process = expected ∧
    runExport runtime afterSroa 2 5 process = expected := by
  exact ⟨rfl, rfl, rfl⟩

end BeamcProofs.Opt.FullPassSound.Sroa
