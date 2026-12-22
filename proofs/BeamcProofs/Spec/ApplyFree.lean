import BeamcProofs.Spec.FullRuntime
import BeamcProofs.Spec.F0Builtins
import BeamcProofs.Spec.ApplyFreeVal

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

/-- The builtins R-RT-BIF-APPLYFREE's per-builtin basis covers (its docstring and `TCB-ORACLE`
name each one's reason). The clause is stated over this list, not over `f0Builtins`:
`f0Builtins_sub_applyFreeBasis` fails to build when a builtin is admitted without a basis
here (Fable on #2022). -/
def applyFreeBasis : List (String × String × Nat) :=
  [("erlang", "get_module_info", 1), ("erlang", "get_module_info", 2), ("erlang", "display", 1),
    ("erlang", "halt", 2), ("erlang", "load_nif", 2), ("erlang", "nif_error", 1),
    ("erlang", "exit", 1), ("erlang", "monotonic_time", 1),
    ("ets", "whereis", 1), ("ets", "safe_fixtable", 2), ("erlang", "alias", 1),
    ("os", "system_time", 1)]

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
fun; `erlang:exit/1` raises `exit` with its argument as the reason (`b_exit1`, by reference, no
frame); `erlang:monotonic_time/1` returns an integer or raises `badarg`; `ets:whereis/1`
returns the table id (a local reference) or `undefined`, `ets:safe_fixtable/2` returns `true`, each or
raises `badarg`; `erlang:alias/1` returns a fresh local reference or raises
`badarg`; `os:system_time/1` returns an
integer or raises `badarg`. No builtin of the list returns a term read from the world store
(`persistent_term:get`, `ets:lookup` are not in it: their results are the world's, not the
arguments'). A raise's reason is an atom or a tuple of atoms and the arguments. Tested: machev-probe C9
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


/-! ## The pure-BIF table keeps `ApplyFree`

`Runtime.bifStep` evaluates a pure MFA as `inlineBifOutcome`, `arithBifOutcome` or `typedBifOutcome`, without the oracle and
without an `evBif` event: its result is a subterm of an argument (`element`, `hd`, `tl`), an integer, a
float or an exception of an atom. -/

section PureBif

open BeamcCore.Opt

variable {names : Nat → String}

theorem bifError_applyFree (a : Nat) : (bifError a).ApplyFree names := ⟨.atom a, .nil⟩

theorem intOutcome_applyFree (n : Int) : (intOutcome n).ApplyFree names := by
  unfold intOutcome; split
  · exact .int n
  · exact bifError_applyFree _

theorem sizeOutcome_applyFree (n : Nat) : (sizeOutcome n).ApplyFree names := by
  unfold sizeOutcome; split
  · exact intOutcome_applyFree _
  · exact bifError_applyFree _

theorem shiftOutcome_applyFree (x k : Int) : (shiftOutcome x k).ApplyFree names := by
  unfold shiftOutcome
  repeat' split
  all_goals first | exact .int _ | exact bifError_applyFree _ | exact intOutcome_applyFree _

theorem intBinOutcome_applyFree {f : Int → Int → BifOutcome}
    (hf : ∀ x y, (f x y).ApplyFree names) (args : List FullVal) :
    (intBinOutcome f args).ApplyFree names := by
  unfold intBinOutcome; split
  · exact hf _ _
  · exact bifError_applyFree _

theorem inlineBifOutcome_applyFree (intrinsic : ssa.InlineBif) {args : List FullVal}
    (h : ∀ a ∈ args, a.ApplyFree names) : (inlineBifOutcome intrinsic args).ApplyFree names := by
  cases intrinsic <;> simp only [inlineBifOutcome]
  all_goals first
    | exact intBinOutcome_applyFree (fun x y => by
        first
          | exact intOutcome_applyFree _
          | exact shiftOutcome_applyFree _ _
          | (split <;> first | exact bifError_applyFree _ | exact intOutcome_applyFree _)) args
    | skip
  all_goals
    first
      | (unfold elementOutcome; repeat' split
         all_goals first
           | exact bifError_applyFree _
           | (rename_i heq
              have ht := h _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
              simp only [af_tuple_iff] at ht
              exact ht _ (List.mem_of_getElem? heq)))
      | (unfold tupleSizeOutcome; split
         · exact sizeOutcome_applyFree _
         · exact bifError_applyFree _)
      | (unfold hdOutcome; split
         · have hc := h _ (List.mem_singleton_self _)
           simp only [af_cons_iff] at hc
           exact hc.1
         · exact bifError_applyFree _)
      | (unfold tlOutcome; split
         · have hc := h _ (List.mem_singleton_self _)
           simp only [af_cons_iff] at hc
           exact hc.2
         · exact bifError_applyFree _)
      | (unfold byteSizeOutcome; split
         · exact sizeOutcome_applyFree _
         · exact bifError_applyFree _)
      | (unfold bitSizeOutcome; split
         · exact sizeOutcome_applyFree _
         · exact bifError_applyFree _)
      | (unfold sqrtOutcome; repeat' split
         all_goals first
           | exact bifError_applyFree _
           | (unfold sqrtOfDouble; split
              · exact .floatBits _
              · exact bifError_applyFree _))
      | (unfold truncOutcome; repeat' split
         all_goals first | exact bifError_applyFree _ | exact intOutcome_applyFree _)
      | (unfold bnotOutcome; split
         · exact intOutcome_applyFree _
         · exact bifError_applyFree _)

theorem arithBifOutcome_applyFree (op : I64Op) (args : List FullVal) :
    (arithBifOutcome op args).ApplyFree names := by
  unfold arithBifOutcome
  split
  · rename_i a b
    cases h : mixedArithmetic op.floatOp op.eval a b with
    | none => exact bifError_applyFree _
    | some v =>
      unfold mixedArithmetic at h
      split at h
      · cases h
        simp only [arithClass]
        split
        · rename_i heq
          split at heq <;> cases heq
          exact .int _
        · rename_i heq
          split at heq <;> cases heq
          exact bifError_applyFree _
      · obtain ⟨⟨bits, rfl⟩, -⟩ := mixedFloat_some h
        exact .floatBits _
  · exact bifError_applyFree _

theorem typedBifOutcome_applyFree (typed : TypedBif) {args : List FullVal}
    (h : ∀ a ∈ args, a.ApplyFree names) : (typedBifOutcome typed args).ApplyFree names := by
  have badmap : ∀ v ∈ args, (badmapError v).ApplyFree names := fun v hv =>
    ⟨.tuple (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                rintro _ (rfl | rfl); exacts [.atom _, h _ hv]), .nil⟩
  have rounding : ∀ r, (roundingOutcome r args).ApplyFree names := by
    intro r
    unfold roundingOutcome
    split
    · exact .int _
    · split
      · exact .int _
      · exact bifError_applyFree _
    · exact bifError_applyFree _
  cases typed <;> simp only [typedBifOutcome]
  · unfold mapSizeOutcome
    split
    · exact .int _
    · exact badmap _ (by simp)
    · exact bifError_applyFree _
  · unfold isMapKeyOutcome
    split
    · exact .atom _
    · exact badmap _ (by simp)
    · exact bifError_applyFree _
  all_goals exact rounding _

theorem pureOutcome_applyFree {table : List String} {modAtom funAtom : Nat} {args : List FullVal}
    {outcome : BifOutcome} (h : ∀ a ∈ args, a.ApplyFree names)
    (pure : pureOutcome table modAtom funAtom args = some outcome) : outcome.ApplyFree names := by
  unfold pureOutcome at pure
  split at pure
  · cases pure; exact inlineBifOutcome_applyFree _ h
  · split at pure
    · cases pure; exact arithBifOutcome_applyFree _ args
    · obtain ⟨typed, -, rfl⟩ := Option.map_eq_some_iff.mp pure
      exact typedBifOutcome_applyFree typed h

/-- **A builtin call keeps `ApplyFree`** when it is a pure MFA (no event) or the trusted
clause covers it. The trace says which: an oracle call emits its `evBif` (`bifStep_trace_of`). -/
theorem bifStep_applyFree {World : Type} {runtime : Runtime World}
    (hbif : AdmittedBifsApplyFree runtime names) {world : World} {callerMod modAtom funAtom : Nat}
    {args : List FullVal} (h : ∀ a ∈ args, a.ApplyFree names)
    (admitted : (pureOutcome runtime.atomNames modAtom funAtom args).isNone →
      (names modAtom, names funAtom, args.length) ∈ applyFreeBasis) :
    (runtime.bifStep world callerMod modAtom funAtom args).1.ApplyFree names := by
  unfold Runtime.bifStep
  split
  · rename_i hp
    exact pureOutcome_applyFree h hp
  · rename_i hn
    have := hbif world callerMod modAtom funAtom args (admitted (by simp [hn])) h
    unfold Runtime.bifStep at this
    simp only [hn] at this
    exact this

end PureBif

end BeamcProofs.Spec
