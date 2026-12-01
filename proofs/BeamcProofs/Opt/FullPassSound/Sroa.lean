import BeamcProofs.Opt.FullPassSound.Pipeline

namespace BeamcProofs.Opt.FullPassSound.Sroa

open Spec FullSsa FullMachine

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
  code #[
    seven 0, pair [.param 1, .param 1], returnSlot 2,
    .control (.callDirect 0 [] (.keep 0)), .prim ⟨.tupleGet 1, [.param 1], [1], none⟩,
    returnSlot 1] 3

private def callPairWorker : Block :=
  .control (.callWorker 6 [] [] (.keepMany [0, 1]))

private def afterSroa : Program :=
  code #[
    callPairWorker, .prim ⟨.gcSafepoint 3, [], [], none⟩, pair [.param 1, .param 2], returnSlot 2,
    callPairWorker, returnSlot 1,
    seven 0, pair [.param 1, .param 1], .control (.retMany [.param 1, .param 1])] 4

private def runExport (runtime : Runtime World) (program : Program) (function fuel : Nat)
    (process : Process World) : Trace :=
  let call : ExportedCall := ⟨0, function, []⟩
  match call.entry program with
  | none => []
  | some entry =>
    let initial := State.initial entry { process with reds := 1 } []
    eraseRuntimeEvents (TracedStep.run (step runtime program) fuel initial).1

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
