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
  | unresolvedLocal _ => cases hOut
  | legacyFun => cases hOut
  | appliedUnwrap _ _ => cases hOut
  | closureUnwrap _ _ => cases hOut

/-- **A closure the source cannot resolve, the target cannot either** (SAFEFROM-ORACLE-STUCK C4):
every target entry has a source entry of the same signature. -/
theorem missing_transfer {srcFuns tgtFuns : FunEntries} {m index : Nat} {sig : FunSignature}
    (reverse : ∀ m index e', tgtFuns m index = some e' →
      ∃ e, srcFuns m index = some e ∧ e.signature = e'.signature)
    (missing : ∀ pc, srcFuns m index ≠ some ⟨pc, sig⟩) : ∀ pc, tgtFuns m index ≠ some ⟨pc, sig⟩ := by
  intro pc found
  obtain ⟨e, src, same⟩ := reverse m index _ found
  apply missing e.pc
  rw [src]
  cases e
  simp only at same
  rw [same]

/-- **A faulting call faults alike on the target**: the faults depend only on the callee's shape, the
arity, and whether the export table names the key (`classify`). -/
theorem resolution_transfer_fault {World : Type} {runtime : Runtime World} {srcExports tgtExports : Exports} {srcFuns tgtFuns : FunEntries}
    {values : List FullVal} {callee : LiftIndirect.Callee} {exc : Exception}
    (source : LiftIndirect.Resolution runtime srcExports srcFuns values callee (.fault exc))
    (classes : ∀ m f a, classify tgtExports m f a = classify srcExports m f a)
    (reverse : ∀ m index e', tgtFuns m index = some e' →
      ∃ e, srcFuns m index = some e ∧ e.signature = e'.signature)
    :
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
  | unresolvedLocal missing => cases hOut; exact .unresolvedLocal (missing_transfer reverse missing)
  | legacyFun => cases hOut; exact .legacyFun
  | appliedUnwrap _ _ => cases hOut
  | closureUnwrap _ _ => cases hOut

/-! ## Calls unwrapped as `erlang:apply/2,3` (`APPLY-VIA-CALLFUN`)

`unwrapApply` reads only the runtime and the values, so both sides unwrap alike; what the unwrapped
call resolves to moves across the lift as a resolved call does. -/

private theorem classify_function {srcExports tgtExports : Exports}
    (classes : ∀ m f a, classify tgtExports m f a = classify srcExports m f a) {m f a pc : Nat}
    (found : srcExports m f a = .function pc) : ∃ pc', tgtExports m f a = .function pc' := by
  have same := classes m f a
  simp only [classify, found] at same
  cases target : tgtExports m f a with
  | function pc' => exact ⟨pc', rfl⟩
  | builtin => rw [target] at same; cases same
  | undefined => rw [target] at same; cases same

private theorem classify_other {srcExports tgtExports : Exports}
    (classes : ∀ m f a, classify tgtExports m f a = classify srcExports m f a) {m f a : Nat} {e : Export}
    (notFn : ∀ pc, e ≠ .function pc) (found : srcExports m f a = e) : tgtExports m f a = e := by
  have same := classes m f a
  cases target : tgtExports m f a with
  | function pc' =>
    simp only [classify, found, target] at same
    cases e with
    | function pc => exact absurd rfl (notFn pc)
    | builtin => cases same
    | undefined => cases same
  | builtin =>
    simp only [classify, found, target] at same
    cases e with
    | function pc => exact absurd rfl (notFn pc)
    | builtin => rfl
    | undefined => cases same
  | undefined =>
    simp only [classify, found, target] at same
    cases e with
    | function pc => exact absurd rfl (notFn pc)
    | builtin => cases same
    | undefined => rfl

/-- An unwrapped outcome that is not an entry (a builtin or a fault) is the same on the target. -/
theorem unwraps_transfer_other {World : Type} {runtime : Runtime World} {srcExports tgtExports : Exports}
    {srcFuns tgtFuns : FunEntries} {m f cost : Nat} {values : List FullVal} {evs : Trace}
    {inner : LiftIndirect.Outcome} (notEnter : ∀ point args, inner ≠ .enter point args)
    (source : LiftIndirect.Unwraps runtime srcExports srcFuns m f values cost evs inner)
    (classes : ∀ m f a, classify tgtExports m f a = classify srcExports m f a)
    (reverse : ∀ m index e', tgtFuns m index = some e' →
      ∃ e, srcFuns m index = some e ∧ e.signature = e'.signature)
    :
    LiftIndirect.Unwraps runtime tgtExports tgtFuns m f values cost evs inner := by
  cases source with
  | function _ _ => exact absurd rfl (notEnter _ _)
  | builtin unwrapped found =>
    exact .builtin unwrapped (classify_other classes (fun _ h => nomatch h) found)
  | undefined unwrapped found =>
    exact .undefined unwrapped (classify_other classes (fun _ h => nomatch h) found)
  | localEntry _ _ _ _ => exact absurd rfl (notEnter _ _)
  | localBadArity unwrapped arity => exact .localBadArity unwrapped arity
  | raise unwrapped => exact .raise unwrapped
  | localUnresolved unwrapped arity missing =>
    exact .localUnresolved unwrapped arity (missing_transfer reverse missing)

/-- An unwrapped entry is an entry on the target too, in the same module with the same arguments. -/
theorem unwraps_transfer_enter {World : Type} {runtime : Runtime World} {srcExports tgtExports : Exports}
    {srcFuns tgtFuns : FunEntries} {m f cost : Nat} {values passed : List FullVal} {evs : Trace}
    {entry : Point}
    (source : LiftIndirect.Unwraps runtime srcExports srcFuns m f values cost evs (.enter entry passed))
    (signatures : ∀ m index e, srcFuns m index = some e →
      ∃ e', tgtFuns m index = some e' ∧ e'.signature = e.signature)
    (classes : ∀ m f a, classify tgtExports m f a = classify srcExports m f a) :
    ∃ targetEntry : Point, targetEntry.modAtom = entry.modAtom ∧
      LiftIndirect.Unwraps runtime tgtExports tgtFuns m f values cost evs (.enter targetEntry passed) := by
  generalize hOut : (LiftIndirect.Outcome.enter entry passed) = out at source
  cases source with
  | function unwrapped found =>
    cases hOut
    obtain ⟨pc', found'⟩ := classify_function classes found
    exact ⟨⟨_, pc'⟩, rfl, .function unwrapped found'⟩
  | builtin _ _ => cases hOut
  | undefined _ _ => cases hOut
  | localEntry unwrapped arity found sig =>
    cases hOut
    obtain ⟨e, target, same⟩ := signatures _ _ _ found
    exact ⟨⟨_, e.pc⟩, rfl, .localEntry unwrapped arity target (same.trans sig)⟩
  | localBadArity _ _ => cases hOut
  | raise _ => cases hOut
  | localUnresolved _ _ _ => cases hOut

/-- `resolution_transfer` for a call unwrapped as `erlang:apply/2,3` into a builtin or a fault. -/
theorem resolution_transfer_unwrapped_other {World : Type} {runtime : Runtime World}
    {srcExports tgtExports : Exports} {srcFuns tgtFuns : FunEntries} {values : List FullVal}
    {callee : LiftIndirect.Callee} {cost : Nat} {evs : Trace} {inner : LiftIndirect.Outcome}
    (notEnter : ∀ point args, inner ≠ .enter point args)
    (source : LiftIndirect.Resolution runtime srcExports srcFuns values callee (.unwrapped cost evs inner))
    (classes : ∀ m f a, classify tgtExports m f a = classify srcExports m f a)
    (reverse : ∀ m index e', tgtFuns m index = some e' →
      ∃ e, srcFuns m index = some e ∧ e.signature = e'.signature)
    :
    LiftIndirect.Resolution runtime tgtExports tgtFuns values callee (.unwrapped cost evs inner) := by
  generalize hOut : (LiftIndirect.Outcome.unwrapped cost evs inner) = out at source
  cases source with
  | appliedUnwrap isApply unwraps =>
    cases hOut; exact .appliedUnwrap isApply (unwraps_transfer_other notEnter unwraps classes reverse)
  | closureUnwrap isApply unwraps =>
    cases hOut; exact .closureUnwrap isApply (unwraps_transfer_other notEnter unwraps classes reverse)
  | applyEntry _ _ => cases hOut
  | localEntry _ => cases hOut
  | exportEntry _ _ => cases hOut
  | undefinedApply _ _ => cases hOut
  | undefinedClosure _ _ => cases hOut
  | badApply _ => cases hOut
  | badFun _ => cases hOut
  | badArity _ => cases hOut
  | unresolvedLocal _ => cases hOut
  | legacyFun => cases hOut

/-- `resolution_transfer` for a call unwrapped as `erlang:apply/2,3` into an entry. -/
theorem resolution_transfer_unwrapped_enter {World : Type} {runtime : Runtime World}
    {srcExports tgtExports : Exports} {srcFuns tgtFuns : FunEntries} {values passed : List FullVal}
    {callee : LiftIndirect.Callee} {cost : Nat} {evs : Trace} {entry : Point}
    (source : LiftIndirect.Resolution runtime srcExports srcFuns values callee
      (.unwrapped cost evs (.enter entry passed)))
    (signatures : ∀ m index e, srcFuns m index = some e →
      ∃ e', tgtFuns m index = some e' ∧ e'.signature = e.signature)
    (classes : ∀ m f a, classify tgtExports m f a = classify srcExports m f a) :
    ∃ targetEntry : Point, targetEntry.modAtom = entry.modAtom ∧
      LiftIndirect.Resolution runtime tgtExports tgtFuns values callee
        (.unwrapped cost evs (.enter targetEntry passed)) := by
  generalize hOut : (LiftIndirect.Outcome.unwrapped cost evs (.enter entry passed)) = out at source
  cases source with
  | appliedUnwrap isApply unwraps =>
    cases hOut
    obtain ⟨te, same, u⟩ := unwraps_transfer_enter unwraps signatures classes
    exact ⟨te, same, .appliedUnwrap isApply u⟩
  | closureUnwrap isApply unwraps =>
    cases hOut
    obtain ⟨te, same, u⟩ := unwraps_transfer_enter unwraps signatures classes
    exact ⟨te, same, .closureUnwrap isApply u⟩
  | applyEntry _ _ => cases hOut
  | localEntry _ => cases hOut
  | exportEntry _ _ => cases hOut
  | undefinedApply _ _ => cases hOut
  | undefinedClosure _ _ => cases hOut
  | badApply _ => cases hOut
  | badFun _ => cases hOut
  | badArity _ => cases hOut
  | unresolvedLocal _ => cases hOut
  | legacyFun => cases hOut

end BeamcProofs.Top.LiftB0Resolve
