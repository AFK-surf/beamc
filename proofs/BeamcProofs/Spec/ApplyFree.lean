import BeamcProofs.Spec.FullRuntime
import BeamcProofs.Spec.F0Builtins

/-!
# Values with no fun `RowSem.applyFun` has no step for (APPLY-VIA-CALLFUN-MACH)

`RowSem.applyFun` (R-RT-ApplyFun) has no successor for (a) an export fun naming
`erlang:apply/2,3` of the call's arity (`resolveMfa`; beamrt unwraps it before any lookup) and
(b) a remote closure, which the source sees as a `.legacy` fun (a fun only the ETF decoder builds;
a certified program's closures come from its own `MakeFun`). `FullVal.ApplyFree names v`: no
subterm of `v` is either (`names`, an atom table such as `Prog.atomName`).

APPLY-VIA-CALLFUN-MACH's derivation (`F0_HOP_PREMISES.jsonl`): (1) no literal is such a fun
(`Top/NarrowLiterals.lean` `pool_no_apply_of_narrow`); (2) the trusted clause here,
`AdmittedBifsApplyFree`: an admitted builtin called on such values returns or raises such values;
(3) every source step keeps the invariant over the whole state; (4) the initial state has it;
(5) carried to `RowSem.applyFun`'s consumers (`tail_fun_top`'s `notApplyFun` / `notLegacy`).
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

/-- The builtins R-RT-BIF-APPLYFREE's per-builtin basis covers (its docstring and `TCB-ORACLE`
name each one's reason). The clause is stated over this list, not over `f0Builtins`:
`f0Builtins_sub_applyFreeBasis` fails to build when a builtin is admitted without a basis
here (Fable on #2022). -/
def applyFreeBasis : List (String × String × Nat) :=
  [("erlang", "get_module_info", 1), ("erlang", "get_module_info", 2), ("erlang", "display", 1),
    ("erlang", "halt", 2), ("erlang", "load_nif", 2), ("erlang", "nif_error", 1)]

/-- Every admitted builtin has an R-RT-BIF-APPLYFREE basis. -/
theorem f0Builtins_sub_applyFreeBasis : ∀ b ∈ f0Builtins, b ∈ applyFreeBasis := by decide

/-- **R-RT-BIF-APPLYFREE** (`TCB-ORACLE`, APPLY-VIA-CALLFUN-MACH step 2): a builtin of
`applyFreeBasis` (which contains every admitted builtin, `F0Builtin`) called on `ApplyFree` arguments returns or raises
`ApplyFree` values. Per builtin (beamrt `bif.rs`): `erlang:get_module_info/1,2` returns atoms,
lists, tuples, binaries and the decoded `Attr` / `CInf` terms, whose ETF the certified build
accepts only of allowlisted tags, none of them `NEW_FUN_EXT` / `EXPORT_EXT` / `FUN_EXT`
(`reflection_etf`, #1732; the decoder's faithfulness is RT-MODULE-INFO-ETF); `erlang:display/1`
returns `true`; `erlang:halt/2` does not return (`badarg` on bad arguments); `erlang:load_nif/2`
returns `ok` or `{error, {Reason, Text}}` with atoms and a string; `erlang:nif_error/1` raises
`error` with its argument as the reason and a stack-trace frame holding the argument, building no
fun. A raise's reason is an atom or a tuple of atoms and the arguments. Tested: machev-probe C9
on every admitted builtin's returned value and raised exception reason (no export fun naming
`erlang:apply/2,3`, no code-0 fun); the stack-trace half rests on reading the code
(`nif_error/1`'s frame holds only its argument, the other builtins add no frame with a fun).
Admitting a builtin whose result may hold such a fun (`erlang:make_fun/3`, `binary_to_term/1,2`,
a port family decoding external terms) needs this clause stated for it first. -/
def AdmittedBifsApplyFree {World : Type} (runtime : Runtime World) (names : Nat → String) : Prop :=
  ∀ world callerMod modAtom funAtom (args : List FullVal),
    (names modAtom, names funAtom, args.length) ∈ applyFreeBasis →
    (∀ a ∈ args, a.ApplyFree names) →
    (runtime.bifStep world callerMod modAtom funAtom args).1.ApplyFree names

/-- R-RT-BIF-APPLYFREE at an admitted builtin (`F0Builtin`, through
`f0Builtins_sub_applyFreeBasis`). -/
theorem AdmittedBifsApplyFree.of_f0 {World : Type} {runtime : Runtime World} {names : Nat → String}
    (h : AdmittedBifsApplyFree runtime names) {world : World} {callerMod modAtom funAtom : Nat}
    {args : List FullVal} (f0 : F0Builtin (names modAtom) (names funAtom) args.length)
    (free : ∀ a ∈ args, a.ApplyFree names) :
    (runtime.bifStep world callerMod modAtom funAtom args).1.ApplyFree names :=
  h world callerMod modAtom funAtom args (f0Builtins_sub_applyFreeBasis _ f0) free

/-- An `ApplyFree` export fun of the call's arity names no `erlang:apply/2,3`, and no `ApplyFree`
value is a `.legacy` fun: the two premises `tail_fun_top` asks of the applied fun
(`notApplyFun`, `notLegacy`). -/
theorem FullVal.ApplyFree.not_apply {names : Nat → String} {v : FullVal}
    (h : v.ApplyFree names) {modAtom funAtom arity : Nat} {env : List FullVal}
    (hv : v = .fn (.exported modAtom funAtom arity) env) :
    ¬ IsApplyName names modAtom funAtom arity := by
  subst hv
  cases h with
  | exportedFn notApply _ => exact notApply

theorem FullVal.ApplyFree.not_legacy {names : Nat → String} {v : FullVal}
    (h : v.ApplyFree names) (e : Nat) (env : List FullVal) : v ≠ .fn (.legacy e) env := by
  rintro rfl
  cases h

end BeamcProofs.Spec
