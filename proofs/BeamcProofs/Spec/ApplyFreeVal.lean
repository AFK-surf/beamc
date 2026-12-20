import BeamcProofs.Spec.EventTrace

/-!
# `FullVal.ApplyFree`: values with no fun `RowSem.applyFun` has no step for

The value-level definitions of APPLY-VIA-CALLFUN-MACH (`Spec/ApplyFree.lean` states the trusted
builtin clause over them). They sit below `Spec/FullPrim.lean`, which proves that every primitive
keeps them (`Prim.eval_applyFree`).
-/

namespace BeamcProofs.Spec

/-- The atom names of `erlang:apply/2` or `erlang:apply/3`. -/
def IsApplyName (names : Nat → String) (modAtom funAtom arity : Nat) : Prop :=
  names modAtom = "erlang" ∧ names funAtom = "apply" ∧ (arity = 2 ∨ arity = 3)

/-- **No subterm is a fun `RowSem.applyFun` has no step for**: no export fun naming
`erlang:apply/2,3` (by the atom table `names`) and no `.legacy` fun. Every other constructor is
free when its subterms are. -/
inductive FullVal.ApplyFree (names : Nat → String) : FullVal → Prop where
  | int (n : Int) : FullVal.ApplyFree names (.int n)
  | floatBits (bits : UInt64) : FullVal.ApplyFree names (.floatBits bits)
  | atom (id : Nat) : FullVal.ApplyFree names (.atom id)
  | nil : FullVal.ApplyFree names .nil
  | cons {head tail : FullVal} : FullVal.ApplyFree names head → FullVal.ApplyFree names tail →
      FullVal.ApplyFree names (.cons head tail)
  | tuple {elems : List FullVal} : (∀ value ∈ elems, FullVal.ApplyFree names value) →
      FullVal.ApplyFree names (.tuple elems)
  | bitstring (slice : BitSlice) : FullVal.ApplyFree names (.bitstring slice)
  | map {entries : List (FullVal × FullVal)} :
      (∀ entry ∈ entries, FullVal.ApplyFree names entry.1) →
      (∀ entry ∈ entries, FullVal.ApplyFree names entry.2) →
      FullVal.ApplyFree names (.map entries)
  | localFn {modAtom index arity : Nat} {env : List FullVal} :
      (∀ value ∈ env, FullVal.ApplyFree names value) →
      FullVal.ApplyFree names (.fn (.local modAtom index arity) env)
  | exportedFn {modAtom funAtom arity : Nat} {env : List FullVal} :
      ¬ IsApplyName names modAtom funAtom arity →
      (∀ value ∈ env, FullVal.ApplyFree names value) →
      FullVal.ApplyFree names (.fn (.exported modAtom funAtom arity) env)
  | record {modAtom nameAtom : Nat} {visibility : RecordVisibility}
      {fields : List (Nat × FullVal)} : (∀ field ∈ fields, FullVal.ApplyFree names field.2) →
      FullVal.ApplyFree names (.record modAtom nameAtom visibility fields)
  | pid (identity : EntityId) : FullVal.ApplyFree names (.pid identity)
  | port (identity : EntityId) : FullVal.ApplyFree names (.port identity)
  | ref (identity : EntityId) : FullVal.ApplyFree names (.ref identity)
  | matchCtx (address : Nat) : FullVal.ApplyFree names (.matchCtx address)
  | rawStacktrace {cls : ExcClass} {stacktrace : FullVal} :
      FullVal.ApplyFree names stacktrace →
      FullVal.ApplyFree names (.rawStacktrace cls stacktrace)
  | i64 (value : Int64) : FullVal.ApplyFree names (.i64 value)
  | f64 (bits : UInt64) : FullVal.ApplyFree names (.f64 bits)
  | bool (value : Bool) : FullVal.ApplyFree names (.bool value)

/-- An exception whose reason and stack trace are `ApplyFree`. -/
def Exception.ApplyFree (names : Nat → String) (e : Exception) : Prop :=
  e.reason.ApplyFree names ∧ e.stacktrace.ApplyFree names

/-- A builtin's outcome whose value, or raised exception, is `ApplyFree`. -/
def BifOutcome.ApplyFree (names : Nat → String) : BifOutcome → Prop
  | .returned v => v.ApplyFree names
  | .raised e => e.ApplyFree names

end BeamcProofs.Spec
