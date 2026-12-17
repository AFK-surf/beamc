import BeamcProofs.Sim.BeamToSsa.LiftIndirect

/-! # funs/apply, `CALL-RESOLVES`: moving a call's resolution across the lift

`LiftIndirect.Resolution` on the source tables gives the one on the target tables when the two closure
table has, for each source closure entry, an entry with the same signature (the FunT agreement of item F) and the two export
tables classify every key alike (`classify`, V5's `APPLY-CALLEE-AGREE`). The entry points may differ (the
target relocates code); their relation is the callee entry (`CALLEE-ENTRY-INDIRECT`). The arguments
the callee receives are the same. -/

namespace BeamcProofs.Top.LiftB0Resolve

open Spec FullMachine
open BeamcProofs.Sim.BeamToSsa

/-- How an export table classifies a key, the function branch without its entry
(`APPLY-CALLEE-AGREE`, V5 v3 §1): a function, a builtin, or undefined. -/
def classify (exports : Exports) (m f a : Nat) : Export :=
  match exports m f a with
  | .function _ => .function 0
  | other => other

/-- **A resolved call resolves on the target too**, entering the same module with the same
arguments. -/
theorem resolution_transfer {World : Type} {runtime : Runtime World} {srcExports tgtExports : Exports} {srcFuns tgtFuns : FunEntries}
    {values : List FullVal} {callee : LiftIndirect.Callee} {entry : Point} {passed : List FullVal}
    (source : LiftIndirect.Resolution runtime srcExports srcFuns values callee (.enter entry passed))
    (signatures : ∀ m index e, srcFuns m index = some e →
      ∃ e', tgtFuns m index = some e' ∧ e'.signature = e.signature)
    (classes : ∀ m f a, classify tgtExports m f a = classify srcExports m f a) :
    ∃ targetEntry : Point, targetEntry.modAtom = entry.modAtom ∧
      LiftIndirect.Resolution runtime tgtExports tgtFuns values callee (.enter targetEntry passed) := by
  have exported : ∀ m f a pc, srcExports m f a = .function pc → ∃ pc', tgtExports m f a = .function pc' := by
    intro m f a pc found
    have same := classes m f a
    simp only [classify, found] at same
    cases target : tgtExports m f a with
    | function pc' => exact ⟨pc', rfl⟩
    | builtin => rw [target] at same; cases same
    | undefined => rw [target] at same; cases same
  generalize hOut : (LiftIndirect.Outcome.enter entry passed) = out at source
  cases source with
  | applyEntry notApply found =>
    obtain ⟨pc', found'⟩ := exported _ _ _ _ found
    cases hOut
    exact ⟨⟨_, pc'⟩, rfl, .applyEntry notApply found'⟩
  | @localEntry m index pc captures found =>
    cases hOut
    obtain ⟨e, target, same⟩ := signatures m index _ found
    refine ⟨⟨m, e.pc⟩, rfl, ?_⟩
    have shape : e = ⟨e.pc, ⟨values.length, captures.length⟩⟩ := by
      cases e; simp only at same; rw [same]
    rw [shape] at target
    exact .localEntry target
  | exportEntry notApply found =>
    obtain ⟨pc', found'⟩ := exported _ _ _ _ found
    cases hOut
    exact ⟨⟨_, pc'⟩, rfl, .exportEntry notApply found'⟩
  | undefinedApply _ _ => cases hOut
  | undefinedClosure _ _ => cases hOut
  | badApply _ => cases hOut
  | badFun _ => cases hOut
  | badArity _ => cases hOut

/-- **A faulting call faults alike on the target**: the faults depend only on the callee's shape, the
arity, and whether the export table names the key (`classify`). -/
theorem resolution_transfer_fault {World : Type} {runtime : Runtime World} {srcExports tgtExports : Exports} {srcFuns tgtFuns : FunEntries}
    {values : List FullVal} {callee : LiftIndirect.Callee} {exc : Exception}
    (source : LiftIndirect.Resolution runtime srcExports srcFuns values callee (.fault exc))
    (classes : ∀ m f a, classify tgtExports m f a = classify srcExports m f a) :
    LiftIndirect.Resolution runtime tgtExports tgtFuns values callee (.fault exc) := by
  have undefined : ∀ m f a, srcExports m f a = .undefined → tgtExports m f a = .undefined := by
    intro m f a found
    have same := classes m f a
    simp only [classify, found] at same
    cases target : tgtExports m f a with
    | function _ => rw [target] at same; cases same
    | builtin => rw [target] at same; cases same
    | undefined => rfl
  generalize hOut : (LiftIndirect.Outcome.fault exc) = out at source
  cases source with
  | applyEntry _ _ => cases hOut
  | localEntry _ => cases hOut
  | exportEntry _ _ => cases hOut
  | undefinedApply notApply found => cases hOut; exact .undefinedApply notApply (undefined _ _ _ found)
  | undefinedClosure notApply found => cases hOut; exact .undefinedClosure notApply (undefined _ _ _ found)
  | badApply shape => cases hOut; exact .badApply shape
  | badFun shape => cases hOut; exact .badFun shape
  | badArity mismatch => cases hOut; exact .badArity mismatch

end BeamcProofs.Top.LiftB0Resolve
