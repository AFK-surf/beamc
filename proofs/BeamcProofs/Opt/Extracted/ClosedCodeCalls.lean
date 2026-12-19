import BeamcProofs.Opt.Extracted.ClosedCodeFrames

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.ClosedCodeRegion

open Spec FullMachine


/-- One observable export lookup agrees and can only enter the region. -/
structure ExportLookup (inside : Point → Prop) (source target : Exports)
    (modAtom funAtom arity : Nat) : Prop where
  agrees : source modAtom funAtom arity = target modAtom funAtom arity
  entry : ∀ pc, source modAtom funAtom arity = .function pc → inside ⟨modAtom, pc⟩

/-- A matching local closure entry must point into the region. The arity
and capture count are the checks made by the machine before entering it. -/
structure LocalLookup (inside : Point → Prop) (source target : FunEntries)
    (modAtom index arity captures : Nat) : Prop where
  agrees : source modAtom index = target modAtom index
  entry : ∀ entry, source modAtom index = some entry → entry.signature = ⟨arity, captures⟩ →
    inside ⟨modAtom, entry.pc⟩

/-- Every lookup an `erlang:apply/2,3` call may reach after unwrapping (`unwrapApply`): its
target is data, so every export and closure entry must agree and enter the region. -/
structure WholeLookup (inside : Point → Prop) (source target : Exports)
    (sourceFuns targetFuns : FunEntries) : Prop where
  exports : ∀ modAtom funAtom arity, ExportLookup inside source target modAtom funAtom arity
  funs : ∀ modAtom index arity captures,
    LocalLookup inside sourceFuns targetFuns modAtom index arity captures

private theorem returnCall_stays {World : Type} {inside : Point → Prop} {s : State World}
    (started : StateInside inside s) (mode : CallMode) (value : FullVal)
    (returned : ReturnAddressInside inside s.frame.point mode) :
    Stays inside (returnCall s mode value) := by
  cases mode with
  | tail => exact started.returnValues [value]
  | keep dst => exact ⟨⟨returned, started.frame.handlers⟩, started.callers, started.edges⟩
  | keepMany dsts =>
    cases dsts with
    | nil => trivial
    | cons dst rest =>
      cases rest with
      | nil => exact ⟨⟨returned, started.frame.handlers⟩, started.callers, started.edges⟩
      | cons other tail => trivial

private theorem invokeResolved_checked {World : Type} {runtime : Runtime World}
    {inside : Point → Prop} {s : State World} (started : StateInside inside s)
    {source target : Exports} {modAtom funAtom : Nat} {args : List FullVal} {mode : CallMode}
    (lookup : ExportLookup inside source target modAtom funAtom args.length)
    (returned : ReturnAddressInside inside s.frame.point mode) :
    invokeResolved runtime source s modAtom funAtom args mode =
      invokeResolved runtime target s modAtom funAtom args mode ∧
    Stays inside (invokeResolved runtime source s modAtom funAtom args mode) := by
  simp only [invokeResolved, ← lookup.agrees]
  refine ⟨trivial, ?_⟩
  split
  · rename_i pc found
    exact started.enterCall (lookup.entry pc found) args mode returned
  · obtain ⟨outcome, process, event⟩ := runtime.callBif s.process s.currentModule modAtom funAtom args
    apply Stays.prepend
    cases outcome with
    | returned value =>
      refine returnCall_stays ?_ mode value returned
      exact ⟨started.frame, started.callers, started.edges⟩
    | raised exception =>
      refine StateInside.raise ?_ exception
      exact ⟨started.frame, started.callers, started.edges⟩
  · exact started.raise _

private theorem enterLocalFun_checked {World : Type} {runtime : Runtime World} {inside : Point → Prop} {s : State World}
    (started : StateInside inside s) {source target : FunEntries} {funVal : FullVal}
    {modAtom index arity : Nat} {captures args : List FullVal} {mode : CallMode}
    (lookup : LocalLookup inside source target modAtom index arity captures.length)
    (returned : ReturnAddressInside inside s.frame.point mode) :
    enterLocalFun runtime source s funVal modAtom index arity captures args mode =
      enterLocalFun runtime target s funVal modAtom index arity captures args mode ∧
    Stays inside (enterLocalFun runtime source s funVal modAtom index arity captures args mode) := by
  simp only [enterLocalFun, ← lookup.agrees]
  refine ⟨trivial, ?_⟩
  split
  · exact started.raise _
  · split
    · rename_i entry found
      split
      · rename_i signature
        exact started.enterCall (lookup.entry entry found signature) _ mode returned
      · exact started.raise _
    · exact started.raise _

private theorem invokeExport_checked {World : Type} {runtime : Runtime World}
    {inside : Point → Prop} {s : State World} (started : StateInside inside s)
    {source target : Exports} {sourceFuns targetFuns : FunEntries}
    {modAtom funAtom : Nat} {args : List FullVal} {mode : CallMode}
    (lookup : ExportLookup inside source target modAtom funAtom args.length)
    (whole : runtime.isApply modAtom funAtom args.length = true →
      WholeLookup inside source target sourceFuns targetFuns)
    (returned : ReturnAddressInside inside s.frame.point mode) :
    invokeExport runtime source sourceFuns s modAtom funAtom args mode =
      invokeExport runtime target targetFuns s modAtom funAtom args mode ∧
    Stays inside (invokeExport runtime source sourceFuns s modAtom funAtom args mode) := by
  by_cases applies : runtime.isApply modAtom funAtom args.length = true
  · have all := whole applies
    simp only [invokeExport, applies, ↓reduceIte]
    cases unwrapApply runtime modAtom funAtom args with
    | call m f xs evs cost =>
      have charged : StateInside inside (s.charge runtime cost).2 :=
        ⟨started.frame, started.callers, started.edges⟩
      obtain ⟨agrees, stays⟩ := invokeResolved_checked (runtime := runtime) (args := xs) charged
        (all.exports m f xs.length) returned
      exact ⟨congrArg (fun r => TracedStep.prepend (s.charge runtime cost).1 (TracedStep.prepend evs r))
        agrees, (stays.prepend _).prepend _⟩
    | localFun funVal m index arity captures xs evs cost =>
      have charged : StateInside inside (s.charge runtime cost).2 :=
        ⟨started.frame, started.callers, started.edges⟩
      obtain ⟨agrees, stays⟩ := enterLocalFun_checked (runtime := runtime) (funVal := funVal) (args := xs) charged
        (all.funs m index arity captures.length) returned
      exact ⟨congrArg (fun r => TracedStep.prepend (s.charge runtime cost).1 (TracedStep.prepend evs r))
        agrees, (stays.prepend _).prepend _⟩
    | raise exc evs cost =>
      have charged : StateInside inside (s.charge runtime cost).2 :=
        ⟨started.frame, started.callers, started.edges⟩
      exact ⟨rfl, ((charged.raise exc).prepend _).prepend _⟩
  · have notApply : runtime.isApply modAtom funAtom args.length = false := by simpa using applies
    rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeExport_of_not_apply _ _ _ _ _ notApply]
    exact invokeResolved_checked started lookup returned

theorem StateInside.callExt {World : Type} {runtime : Runtime World}
    {inside : Point → Prop} {s : State World} (started : StateInside inside s)
    {source target : Exports} {modAtom funAtom : Nat} {args : List FullVal} {mode : CallMode}
    {sourceFuns targetFuns : FunEntries}
    (lookup : ExportLookup inside source target modAtom funAtom args.length)
    (whole : runtime.isApply modAtom funAtom args.length = true →
      WholeLookup inside source target sourceFuns targetFuns)
    (returned : ReturnAddressInside inside s.frame.point mode) :
    FullMachine.callExt runtime source sourceFuns s modAtom funAtom args mode =
      FullMachine.callExt runtime target targetFuns s modAtom funAtom args mode ∧
    Stays inside (FullMachine.callExt runtime source sourceFuns s modAtom funAtom args mode) := by
  have charged : StateInside inside (s.charge runtime 1).2 := ⟨started.frame, started.callers, started.edges⟩
  obtain ⟨agrees, stays⟩ := invokeExport_checked (runtime := runtime) charged lookup whole returned
  exact ⟨congrArg (TracedStep.prepend (s.charge runtime 1).1) agrees, stays.prepend _⟩

theorem StateInside.apply {World : Type} {runtime : Runtime World}
    {inside : Point → Prop} {s : State World} (started : StateInside inside s)
    {source target : Exports} {modVal funVal : FullVal} {args : List FullVal} {mode : CallMode}
    {sourceFuns targetFuns : FunEntries}
    (lookup : ∀ m n, modVal = .atom m → funVal = .atom n →
      ExportLookup inside source target m n args.length)
    (whole : ∀ m n, modVal = .atom m → funVal = .atom n → runtime.isApply m n args.length = true →
      WholeLookup inside source target sourceFuns targetFuns)
    (returned : ReturnAddressInside inside s.frame.point mode) :
    FullMachine.apply runtime source sourceFuns s modVal funVal args mode =
      FullMachine.apply runtime target targetFuns s modVal funVal args mode ∧
    Stays inside (FullMachine.apply runtime source sourceFuns s modVal funVal args mode) := by
  have charged : StateInside inside (s.charge runtime 1).2 := ⟨started.frame, started.callers, started.edges⟩
  have bad := (charged.raise badarg).prepend (s.charge runtime 1).1
  cases modVal <;> try exact ⟨rfl, bad⟩
  case atom m =>
    cases funVal <;> try exact ⟨rfl, bad⟩
    case atom n =>
      obtain ⟨agrees, stays⟩ := invokeExport_checked (runtime := runtime) charged
        (lookup m n rfl rfl) (whole m n rfl rfl) returned
      exact ⟨congrArg (fun result => (result.prepend [.evApply m n args]).prepend (s.charge runtime 1).1) agrees,
        (stays.prepend _).prepend _⟩

theorem StateInside.callFun {World : Type} {runtime : Runtime World}
    {inside : Point → Prop} {s : State World} (started : StateInside inside s)
    {source target : Exports} {sourceFuns targetFuns : FunEntries}
    {funVal : FullVal} {args : List FullVal} {mode : CallMode}
    (localEntry : ∀ m index captures, funVal = .fn (.local m index args.length) captures →
      LocalLookup inside sourceFuns targetFuns m index args.length captures.length)
    (exportedEntry : ∀ m n captures, funVal = .fn (.exported m n args.length) captures →
      ExportLookup inside source target m n args.length)
    (exportedWhole : ∀ m n captures, funVal = .fn (.exported m n args.length) captures →
      runtime.isApply m n args.length = true → WholeLookup inside source target sourceFuns targetFuns)
    (returned : ReturnAddressInside inside s.frame.point mode) :
    FullMachine.callFun runtime source sourceFuns s funVal args mode =
      FullMachine.callFun runtime target targetFuns s funVal args mode ∧
    Stays inside (FullMachine.callFun runtime source sourceFuns s funVal args mode) := by
  have charged : StateInside inside (s.charge runtime 1).2 := ⟨started.frame, started.callers, started.edges⟩
  cases funVal <;> try exact ⟨rfl, (charged.raise _).prepend _⟩
  case fn callee captures =>
    cases callee with
    | legacy => exact ⟨rfl, ((charged.raise _).prepend _).prepend _⟩
    | «local» m index arity =>
      by_cases arityMatches : args.length = arity
      · subst arity
        have lookup := localEntry m index captures rfl
        simp only [FullMachine.callFun, ne_eq, not_true_eq_false, ite_false, ← lookup.agrees]
        refine ⟨by trivial, Stays.prepend (Stays.prepend ?_ _) _⟩
        split
        · rename_i entry found
          split
          · rename_i signature
            exact charged.enterCall (lookup.entry entry found signature) _ mode returned
          · exact charged.raise _
        · exact charged.raise _
      · simp only [FullMachine.callFun, ite_eq_left arityMatches]
        exact ⟨by trivial, ((charged.raise _).prepend _).prepend _⟩
    | exported m n arity =>
      by_cases arityMatches : args.length = arity
      · subst arity
        obtain ⟨agrees, stays⟩ := invokeExport_checked (runtime := runtime) charged
          (exportedEntry m n captures rfl) (exportedWhole m n captures rfl) returned
        simp only [FullMachine.callFun, ite_true]
        exact ⟨congrArg (fun result =>
          (result.prepend [.evFunCall (.exported m n args.length) args]).prepend (s.charge runtime 1).1) agrees,
          (stays.prepend _).prepend _⟩
      · simp only [FullMachine.callFun, ite_eq_right arityMatches]
        exact ⟨by trivial, ((charged.raise _).prepend _).prepend _⟩

end BeamcProofs.Opt.Extracted.ClosedCodeRegion
