import BeamcProofs.Opt.FullPassSound.Licm.Budget
import BeamcProofs.Opt.FullPassSound.Gvn.CallAgreement

namespace BeamcProofs.Opt.FullPassSound.Licm

open Spec FullMachine FullSsa Gvn

/-- Raw primitive executions take the same value result or failure.
A failure can use two different addresses when its edge enters a preheader. -/
inductive PrimitivePair (runtime : Runtime World) (old new : State World)
    (body : PrimBlock) (relocateExit : Nat → Nat) :
    TracedStep (State World) → TracedStep (State World) → Prop where
  | stuck : PrimitivePair runtime old new body relocateExit .stuck .stuck
  | done (trace : Trace) (outcome : Final) :
      PrimitivePair runtime old new body relocateExit (.done trace outcome) (.done trace outcome)
  | normal (process : Process World) (trace : Trace) {values : List FullVal} {left right : RegFile}
      (writesSource : bindResults old.frame.regs body.replacements values = some left)
      (writesTarget : bindResults new.frame.regs body.replacements values = some right) :
      PrimitivePair runtime old new body relocateExit
        (.next trace (({old with process} : State World).advance.withRegs left))
        (.next trace (({new with process} : State World).advance.withRegs right))
  | side (process : Process World) (trace : Trace) {pc : Nat} (exit : body.failBlock = some pc) :
      PrimitivePair runtime old new body relocateExit
        ((jump runtime {old with process} pc).prepend trace)
        ((jump runtime {new with process} (relocateExit pc)).prepend trace)

theorem match_primitive (runtime : Runtime World) (old new : State World)
    (body : PrimBlock) (relocateExit : Nat → Nat)
    (sameModule : new.currentModule = old.currentModule)
    (sameProcess : new.process = old.process)
    (noHandlers : NoReferenceHandlers old) (noTargetHandlers : NoReferenceHandlers new)
    (reads : ∀ arg ∈ body.args, arg.read new.frame.regs = arg.read old.frame.regs) :
    PrimitivePair runtime old new body relocateExit (execPrim runtime old body)
      (execPrim runtime new {body with failBlock := body.failBlock.map relocateExit}) := by
  have args : body.args.mapM (Operand.read new.frame.regs) = body.args.mapM (Operand.read old.frame.regs) := by
    simpa only [List.map_id] using (mapM_read_agreement (rewrite := id) body.args reads)
  unfold execPrim
  simp only [args, sameProcess, sameModule]
  cases fetched : body.args.mapM (Operand.read old.frame.regs) with
  | none => exact .stuck
  | some values =>
    dsimp only
    cases evaluated : body.op.eval runtime old.currentModule old.process values with
    | malformed => exact .stuck
    | values outputs process trace =>
      dsimp only
      cases written : bindResults old.frame.regs body.replacements outputs with
      | none =>
        have absent : bindResults new.frame.regs body.replacements outputs = none := by
          unfold bindResults at written ⊢
          split at written
          · cases written
          · rw [ite_eq_right (by assumption)]
        rw [absent]
        exact .stuck
      | some regs =>
        have length : body.replacements.length = outputs.length := by
          unfold bindResults at written
          split at written
          · assumption
          · cases written
        have installed : bindResults new.frame.regs body.replacements outputs =
            some ((body.replacements.zip outputs).foldl
              (fun register (slot, val) => register.write slot val) new.frame.regs) := by
          simp only [bindResults, length, ite_true]
        rw [installed]
        exact .normal _ _ written installed
    | failed exception process trace =>
      dsimp only
      cases exit : body.failBlock with
      | none =>
        change PrimitivePair runtime old new body relocateExit
          (({old with process} : State World).raise exception |>.prepend trace)
          (({new with process} : State World).raise exception |>.prepend trace)
        unfold State.raise
        rw [unwind_empty_handlers _ _ noHandlers.1 noHandlers.2,
          unwind_empty_handlers _ _ noTargetHandlers.1 noTargetHandlers.2]
        exact .done _ _
      | some pc => exact .side process trace exit

end BeamcProofs.Opt.FullPassSound.Licm
