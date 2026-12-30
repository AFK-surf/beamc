import BeamcProofs.Spec.FullValue

namespace BeamcProofs.Spec

structure Exception where
  cls : ExcClass
  reason : FullVal
  stacktrace : FullVal := .nil
  deriving Repr

inductive BifOutcome where
  | returned (val : FullVal)
  | raised (exception : Exception)
  deriving Repr

inductive Event where
  | evBif (callerMod : Option Nat) (modAtom funAtom : Nat) (args : List FullVal)
      (outcome : BifOutcome)
  | evApply (modAtom funAtom : Nat) (args : List FullVal)
  /-- The target is a language-level identity, independent of code layout. -/
  | evFunCall (target : FunRef) (args : List FullVal)
  | evSend (sender : EntityId) (destination message : FullVal)
  | evRecv (recipient : EntityId) (message : FullVal)
  | evGcSafepoint (words : Nat)
  | evYield
  | evExit (exception : Exception)
  | evReturn (value : FullVal)
  deriving Repr

abbrev Trace := List Event

/-- These names are interned by the program's atom table. They have no fixed global
numeric id, so a program supplies the two ids from its table. -/
structure CallerSensitiveAtoms where
  erlang : Nat
  loadNif : Nat
  deriving Repr

def isCallerModSensitive (atoms : CallerSensitiveAtoms) (modAtom funAtom arity : Nat) : Bool :=
  modAtom == atoms.erlang && funAtom == atoms.loadNif && arity == 2

@[simp] theorem loadNif_sensitive (atoms : CallerSensitiveAtoms) :
    isCallerModSensitive atoms atoms.erlang atoms.loadNif 2 = true := by
  simp [isCallerModSensitive]

def observableCaller (atoms : CallerSensitiveAtoms) (callerMod modAtom funAtom arity : Nat) :
    Option Nat :=
  if isCallerModSensitive atoms modAtom funAtom arity then some callerMod else none

theorem observableCaller_agnostic {atoms : CallerSensitiveAtoms} {modAtom funAtom arity : Nat}
    (h : isCallerModSensitive atoms modAtom funAtom arity = false) (a b : Nat) :
    observableCaller atoms a modAtom funAtom arity =
      observableCaller atoms b modAtom funAtom arity := by
  simp [observableCaller, h]

@[simp] theorem observableCaller_loadNif (atoms : CallerSensitiveAtoms) (callerMod : Nat) :
    observableCaller atoms callerMod atoms.erlang atoms.loadNif 2 = some callerMod := by
  simp [observableCaller]

/-- The environment sees the same projected caller as the trace. A caller-agnostic
BIF cannot inspect a hidden module through the oracle. The world carries state across calls. -/
structure BifRequest where
  callerMod : Option Nat
  modAtom : Nat
  funAtom : Nat
  args : List FullVal
  deriving Repr

def BifRequest.at (atoms : CallerSensitiveAtoms) (callerMod modAtom funAtom : Nat)
    (args : List FullVal) : BifRequest :=
  ⟨observableCaller atoms callerMod modAtom funAtom args.length, modAtom, funAtom, args⟩

def BifRequest.event (req : BifRequest) (outcome : BifOutcome) : Event :=
  .evBif req.callerMod req.modAtom req.funAtom req.args outcome

theorem BifRequest.at_agnostic {atoms : CallerSensitiveAtoms} {modAtom funAtom : Nat}
    {args : List FullVal} (h : isCallerModSensitive atoms modAtom funAtom args.length = false)
    (a b : Nat) :
    BifRequest.at atoms a modAtom funAtom args = BifRequest.at atoms b modAtom funAtom args := by
  simp [BifRequest.at, observableCaller, h]

theorem BifRequest.loadNif_caller_injective (atoms : CallerSensitiveAtoms) {a b : Nat}
    (path info : FullVal)
    (h : BifRequest.at atoms a atoms.erlang atoms.loadNif [path, info] =
      BifRequest.at atoms b atoms.erlang atoms.loadNif [path, info]) : a = b := by
  simpa [BifRequest.at] using congrArg BifRequest.callerMod h

theorem BifRequest.at_congr {atoms : CallerSensitiveAtoms} {modAtom funAtom a b : Nat}
    {args : List FullVal}
    (h : isCallerModSensitive atoms modAtom funAtom args.length = true → a = b) :
    BifRequest.at atoms a modAtom funAtom args = BifRequest.at atoms b modAtom funAtom args := by
  cases hs : isCallerModSensitive atoms modAtom funAtom args.length
  · exact BifRequest.at_agnostic hs a b
  · rw [h hs]

abbrev BifOracle (World : Type) := World → BifRequest → BifOutcome × World

/-- The relational external contract can admit multiple replies. Any deterministic oracle
used to execute a program must take only transitions permitted by the contract. -/
def OracleRefines {World : Type} (oracle : BifOracle World)
    (contract : World → BifRequest → BifOutcome → World → Prop) : Prop :=
  ∀ world request, contract world request (oracle world request).1 (oracle world request).2

/-- Every trace admitted by the implementation must be an admitted source trace. -/
def TraceRefines (implementation specification : Trace → Prop) : Prop :=
  ∀ trace, implementation trace → specification trace

theorem TraceRefines.refl (traces : Trace → Prop) : TraceRefines traces traces :=
  fun _ h => h

theorem TraceRefines.trans {a b c : Trace → Prop}
    (ab : TraceRefines a b) (bc : TraceRefines b c) : TraceRefines a c :=
  fun trace h => bc trace (ab trace h)

inductive Final where
  | returned (value : FullVal)
  | exited (exception : Exception)
  deriving Repr

inductive TracedStep (State : Type) where
  | next (trace : Trace) (state : State)
  | done (trace : Trace) (final : Final)
  | blocked (trace : Trace) (suspended : State)
  | stuck

namespace TracedStep

def prepend (initial : Trace) : TracedStep α → TracedStep α
  | .next tr s => .next (initial ++ tr) s
  | .done tr final => .done (initial ++ tr) final
  | .blocked tr suspended => .blocked (initial ++ tr) suspended
  | .stuck => .stuck

theorem next_deterministic {x : TracedStep α} {a b : α} {ta tb : Trace}
    (ha : x = .next ta a) (hb : x = .next tb b) : ta = tb ∧ a = b := by
  rw [ha] at hb
  cases hb
  exact ⟨rfl, rfl⟩

/-- Retain the prefix already emitted if execution later reaches stuck code. -/
def run (step : α → TracedStep α) : Nat → α → Trace × Option (Final ⊕ α)
  | 0, state => ([], some (.inr state))
  | fuel + 1, state =>
    match step state with
    | .stuck => ([], none)
    | .done tr final => (tr, some (.inl final))
    | .blocked tr suspended => (tr, some (.inr suspended))
    | .next tr state' =>
      let (rest, result) := run step fuel state'
      (tr ++ rest, result)

end TracedStep

def yieldTrace (yielded : Bool) : Trace := if yielded then [.evYield] else []

/-- A scheduler check consumes the cost in the current slice, or yields and charges it
to the replenished slice. The model uses the same threshold as Phase 2. -/
def charge (slice budget cost : Nat) : Trace × Nat :=
  if budget < cost then (yieldTrace true, slice - cost) else ([], budget - cost)

theorem charge_no_yield {slice budget cost rest : Nat}
    (h : charge slice budget cost = ([], rest)) : cost + rest = budget := by
  unfold charge at h
  split at h
  · simp [yieldTrace] at h
  · simp at h
    omega

/-- A contiguous sequence of charged checks with no yield spends at most the incoming
budget. Zero-cost instructions may occur between the checks. -/
inductive Uninterrupted (slice : Nat) : Nat → List Nat → Nat → Prop where
  | nil : Uninterrupted slice budget [] budget
  | cons : charge slice budget cost = ([], next) →
      Uninterrupted slice next costs final → Uninterrupted slice budget (cost :: costs) final

theorem Uninterrupted.bounded {slice budget : Nat} {costs : List Nat} {final : Nat}
    (h : Uninterrupted slice budget costs final) : costs.sum + final = budget := by
  induction h with
  | nil => simp
  | cons charged _ ih =>
    have spent := charge_no_yield charged
    simp only [List.sum_cons]
    omega

theorem Uninterrupted.positive_checks_bounded {slice budget : Nat} {costs : List Nat}
    {final : Nat} (h : Uninterrupted slice budget costs final)
    (positive : ∀ cost ∈ costs, 0 < cost) : costs.length ≤ budget := by
  induction h with
  | nil => simp
  | @cons budget cost next costs _ charged _ ih =>
    have hc := positive cost (by simp)
    have hasBudget := charge_no_yield charged
    have hlen := ih (fun c hm => positive c (by simp [hm]))
    simp only [List.length_cons]
    omega

end BeamcProofs.Spec
