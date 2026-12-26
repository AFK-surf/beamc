import BeamcProofs.Spec.FullRuntime
import BeamcProofs.Sim.MachToIsa.F64Finite

/-!
# Every float a process holds is finite (`FLOAT-FINITE`)

Erlang has no infinity and no NaN. The model's float values carry any 64 bits, and two rows of the source
semantics have no run for bits that are not finite: `floatArith` on such an operand and `trunc/1`,
`round/1`, `ceil/1`, `floor/1` where the lifter gives them no failure edge (`oversized`). This file and
`Spec/FloatFinitePrim.lean`, `Sim/FloatFiniteStep.lean`, `Top/FloatFinite*.lean` prove that a certified run never
gets there: every step keeps `FloatFinite` over the whole state.

* `FullVal.FloatFinite v`: no subterm of `v`, boxed or in a float register, is an infinity or a NaN.
* `WorldStoreFloatFinite`: the trusted clause (`TCB-ORACLE`), that beamrt answers such values.
* The pure-BIF table keeps it (`pureOutcome_floatFinite`), proved.
-/

namespace BeamcProofs.Spec

/-- The double with these bits is finite: its exponent field is not all ones. -/
def FiniteBits (bits : UInt64) : Prop := Sim.F64.exponent (BitVec.ofNat 64 bits.toNat) < 2047

theorem finiteBits_ofBitVec {bits : BitVec 64} (h : Sim.F64.finite bits) :
    FiniteBits (UInt64.ofNat bits.toNat) := by
  unfold FiniteBits
  rw [Sim.F64.ofNat_ofNat_toNat]
  exact h

/-- **No subterm is an infinity or a NaN**, in a float term (`floatBits`) or a float register (`f64`). -/
inductive FullVal.FloatFinite : FullVal → Prop where
  | int (n : Int) : FullVal.FloatFinite (.int n)
  | floatBits {bits : UInt64} : FiniteBits bits → FullVal.FloatFinite (.floatBits bits)
  | atom (id : Nat) : FullVal.FloatFinite (.atom id)
  | nil : FullVal.FloatFinite .nil
  | cons {head tail : FullVal} : FullVal.FloatFinite head → FullVal.FloatFinite tail →
      FullVal.FloatFinite (.cons head tail)
  | tuple {elems : List FullVal} : (∀ value ∈ elems, FullVal.FloatFinite value) →
      FullVal.FloatFinite (.tuple elems)
  | bitstring (slice : BitSlice) : FullVal.FloatFinite (.bitstring slice)
  | map {entries : List (FullVal × FullVal)} :
      (∀ entry ∈ entries, FullVal.FloatFinite entry.1) →
      (∀ entry ∈ entries, FullVal.FloatFinite entry.2) →
      FullVal.FloatFinite (.map entries)
  | fn {target : FunRef} {env : List FullVal} :
      (∀ value ∈ env, FullVal.FloatFinite value) → FullVal.FloatFinite (.fn target env)
  | record {modAtom nameAtom : Nat} {visibility : RecordVisibility}
      {fields : List (Nat × FullVal)} : (∀ field ∈ fields, FullVal.FloatFinite field.2) →
      FullVal.FloatFinite (.record modAtom nameAtom visibility fields)
  | pid (identity : EntityId) : FullVal.FloatFinite (.pid identity)
  | port (identity : EntityId) : FullVal.FloatFinite (.port identity)
  | ref (identity : EntityId) : FullVal.FloatFinite (.ref identity)
  | matchCtx (address : Nat) : FullVal.FloatFinite (.matchCtx address)
  | rawStacktrace {cls : ExcClass} {stacktrace : FullVal} :
      FullVal.FloatFinite stacktrace →
      FullVal.FloatFinite (.rawStacktrace cls stacktrace)
  | i64 (value : Int64) : FullVal.FloatFinite (.i64 value)
  | f64 {bits : UInt64} : FiniteBits bits → FullVal.FloatFinite (.f64 bits)
  | bool (value : Bool) : FullVal.FloatFinite (.bool value)

/-- An exception whose reason and stack trace are `FloatFinite`. -/
def Exception.FloatFinite (e : Exception) : Prop :=
  e.reason.FloatFinite ∧ e.stacktrace.FloatFinite

/-- A builtin's outcome whose value, or raised exception, is `FloatFinite`. -/
def BifOutcome.FloatFinite : BifOutcome → Prop
  | .returned v => v.FloatFinite
  | .raised e => e.FloatFinite

@[simp] theorem ff_leaf_int (n : Int) : FullVal.FloatFinite (.int n) ↔ True := ⟨fun _ => trivial, fun _ => .int n⟩
@[simp] theorem ff_leaf_float (b : UInt64) : FullVal.FloatFinite (.floatBits b) ↔ FiniteBits b :=
  ⟨fun h => by cases h; assumption, .floatBits⟩
@[simp] theorem ff_leaf_atom (a : Nat) : FullVal.FloatFinite (.atom a) ↔ True := ⟨fun _ => trivial, fun _ => .atom a⟩
@[simp] theorem ff_leaf_nil : FullVal.FloatFinite .nil ↔ True := ⟨fun _ => trivial, fun _ => .nil⟩
@[simp] theorem ff_leaf_bits (b : BitSlice) : FullVal.FloatFinite (.bitstring b) ↔ True := ⟨fun _ => trivial, fun _ => .bitstring b⟩
@[simp] theorem ff_leaf_pid (e : EntityId) : FullVal.FloatFinite (.pid e) ↔ True := ⟨fun _ => trivial, fun _ => .pid e⟩
@[simp] theorem ff_leaf_port (e : EntityId) : FullVal.FloatFinite (.port e) ↔ True := ⟨fun _ => trivial, fun _ => .port e⟩
@[simp] theorem ff_leaf_ref (e : EntityId) : FullVal.FloatFinite (.ref e) ↔ True := ⟨fun _ => trivial, fun _ => .ref e⟩
@[simp] theorem ff_leaf_ctx (a : Nat) : FullVal.FloatFinite (.matchCtx a) ↔ True := ⟨fun _ => trivial, fun _ => .matchCtx a⟩
@[simp] theorem ff_leaf_i64 (v : Int64) : FullVal.FloatFinite (.i64 v) ↔ True := ⟨fun _ => trivial, fun _ => .i64 v⟩
@[simp] theorem ff_leaf_f64 (b : UInt64) : FullVal.FloatFinite (.f64 b) ↔ FiniteBits b :=
  ⟨fun h => by cases h; assumption, .f64⟩
@[simp] theorem ff_leaf_bool (v : Bool) : FullVal.FloatFinite (.bool v) ↔ True := ⟨fun _ => trivial, fun _ => .bool v⟩
@[simp] theorem ff_cons_iff (a b : FullVal) :
    FullVal.FloatFinite (.cons a b) ↔ a.FloatFinite ∧ b.FloatFinite :=
  ⟨fun h => by cases h; constructor <;> assumption, fun ⟨h1, h2⟩ => .cons h1 h2⟩
@[simp] theorem ff_tuple_iff (l : List FullVal) :
    FullVal.FloatFinite (.tuple l) ↔ ∀ x ∈ l, x.FloatFinite :=
  ⟨fun h => by cases h; assumption, fun h => .tuple h⟩
@[simp] theorem ff_map_iff (l : List (FullVal × FullVal)) :
    FullVal.FloatFinite (.map l) ↔
      (∀ e ∈ l, e.1.FloatFinite) ∧ ∀ e ∈ l, e.2.FloatFinite :=
  ⟨fun h => by cases h; constructor <;> assumption, fun ⟨h1, h2⟩ => .map h1 h2⟩
@[simp] theorem ff_record_iff (m n : Nat) (v : RecordVisibility) (l : List (Nat × FullVal)) :
    FullVal.FloatFinite (.record m n v l) ↔ ∀ f ∈ l, f.2.FloatFinite :=
  ⟨fun h => by cases h; assumption, fun h => .record h⟩
@[simp] theorem ff_raw_iff (c : ExcClass) (t : FullVal) :
    FullVal.FloatFinite (.rawStacktrace c t) ↔ t.FloatFinite :=
  ⟨fun h => by cases h; assumption, fun h => .rawStacktrace h⟩


/-- **R-RT-FLOAT-FINITE** (`TCB-ORACLE`), the clause: from an `ok` world and on `FloatFinite` arguments every
oracle call answers `FloatFinite` values and leaves an `ok` world. It is trusted only with a start:
`StartsFloatFinite`.

What `ok` means: no term the runtime keeps outside the model's registers, stack frames and mailbox
(`Sim.FloatFinite.State.FloatFinite` has those), and that a later request or fetch can hand to a process, holds
a float that is not finite. As for `WorldStoreApplyFree`, that is this process's own dictionary, every other
process's, the stores (ETS, persistent_term), the messages in flight, the timers' and the exit reasons not yet
fetched; and that every other process keeps it is a closed-world multi-process premise, Lean having no induction
over all processes together.

Unlike `WorldStoreApplyFree` it is asked of **every** builtin the oracle answers, admitted or not, so no step needs a
condition on its trace; the pure ones are proved (`pureOutcome_floatFinite`). Its basis is who can build a float at all:
* compiled code: no float constant is one (the narrow build refuses it, `pool_node_narrow`, `refused_instr`), and
  a step hands over only what the process holds or has computed (`Sim.FloatFinite.step_ok`);
* beamrt, outside tests: a float term comes only from `heap::make_float`. Each of its callers checks
  `is_finite` first, or converts a number that is finite (an integer below `2 ^ 1024`, a duration, a counter), but
  for `prim.rs` `float_box`, which boxes a float register: an arithmetic row's result, which has
  checked it (`prim.rs`, `is_finite`), and no certified code has that row. The external-term decoder raises on
  an infinity or a NaN (`dist/etf.rs`), and `binary_to_float/1`, `list_to_float/1` on one that overflows.
* a NIF's `enif_make_double` refuses one that is not finite (`erl_nif`), and a certified image binds only the libraries beamrt
  carries (N-CLOSED).

Tested: `tools/machev-probe/orc/calltypes.sh` fails (exit 4) on a float that is not finite in a builtin's result, argument
or message, and `float/sffloat.erl` drives the builtins that make floats at their limits. -/
structure WorldStoreFloatFinite (runtime : Runtime World) (ok : World → Prop) : Prop where
  builtin : ∀ world callerMod modAtom funAtom (args : List FullVal), ok world →
    pureOutcome runtime.atomNames modAtom funAtom args = none → (∀ a ∈ args, a.FloatFinite) →
    (runtime.bifStep world callerMod modAtom funAtom args).1.FloatFinite ∧
      ok (runtime.bifStep world callerMod modAtom funAtom args).2.1
  send : ∀ world pid d m, ok world → d.FloatFinite → m.FloatFinite →
    (∀ e, (runtime.send world pid d m).1 = .raised e → e.FloatFinite) ∧
      ok (runtime.send world pid d m).2
  look : ∀ world pid msgs next, ok world → runtime.look world pid = some (msgs, next) →
    (∀ m ∈ msgs, m.2.FloatFinite) ∧ ok next
  fetch : ∀ world pid, ok world →
    (∀ m ∈ (runtime.fetch world pid).1.messages, m.2.FloatFinite) ∧
    (∀ e, (runtime.fetch world pid).1.exit = some e → e.FloatFinite) ∧
      ok (runtime.fetch world pid).2
  pending : ∀ world e, ok world → runtime.pendingExit world = some e → e.FloatFinite

/-- **The premise a run takes** (R-RT-FLOAT-FINITE): some invariant holds of the world it starts in and is kept
by every call. One proposition, so that no statement can carry the clause without the start (`ok := False`
meets the clause alone). It is asked of every `entered` state, a spawned process's and the user-I/O server's as
much as the root's, as `StartsApplyFree` is. -/
def StartsFloatFinite (runtime : Runtime World) (world : World) : Prop :=
  ∃ ok, WorldStoreFloatFinite runtime ok ∧ ok world

/-! ## The pure-BIF table keeps `FloatFinite`

Its floats are a finite argument's square root and the float branch of mixed arithmetic, which checks its result. -/

section PureBif

open BeamcCore.Opt

theorem bifError_floatFinite (a : Nat) : (bifError a).FloatFinite := ⟨.atom a, .nil⟩

theorem intOutcome_floatFinite (n : Int) : (intOutcome n).FloatFinite := by
  unfold intOutcome; split
  · exact .int n
  · exact bifError_floatFinite _

theorem sizeOutcome_floatFinite (n : Nat) : (sizeOutcome n).FloatFinite := by
  unfold sizeOutcome; split
  · exact intOutcome_floatFinite _
  · exact bifError_floatFinite _

theorem shiftOutcome_floatFinite (x k : Int) : (shiftOutcome x k).FloatFinite := by
  unfold shiftOutcome
  repeat' split
  all_goals first | exact .int _ | exact bifError_floatFinite _ | exact intOutcome_floatFinite _

theorem intBinOutcome_floatFinite {f : Int → Int → BifOutcome}
    (hf : ∀ x y, (f x y).FloatFinite) (args : List FullVal) :
    (intBinOutcome f args).FloatFinite := by
  unfold intBinOutcome; split
  · exact hf _ _
  · exact bifError_floatFinite _

theorem inlineBifOutcome_floatFinite (intrinsic : ssa.InlineBif) {args : List FullVal}
    (h : ∀ a ∈ args, a.FloatFinite) : (inlineBifOutcome intrinsic args).FloatFinite := by
  cases intrinsic <;> simp only [inlineBifOutcome]
  all_goals first
    | exact intBinOutcome_floatFinite (fun x y => by
        first
          | exact intOutcome_floatFinite _
          | exact shiftOutcome_floatFinite _ _
          | (split <;> first | exact bifError_floatFinite _ | exact intOutcome_floatFinite _)) args
    | skip
  all_goals
    first
      | (unfold elementOutcome; repeat' split
         all_goals first
           | exact bifError_floatFinite _
           | (rename_i heq
              have ht := h _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
              simp only [ff_tuple_iff] at ht
              exact ht _ (List.mem_of_getElem? heq)))
      | (unfold tupleSizeOutcome; split
         · exact sizeOutcome_floatFinite _
         · exact bifError_floatFinite _)
      | (unfold hdOutcome; split
         · have hc := h _ (List.mem_singleton_self _)
           simp only [ff_cons_iff] at hc
           exact hc.1
         · exact bifError_floatFinite _)
      | (unfold tlOutcome; split
         · have hc := h _ (List.mem_singleton_self _)
           simp only [ff_cons_iff] at hc
           exact hc.2
         · exact bifError_floatFinite _)
      | (unfold byteSizeOutcome; split
         · exact sizeOutcome_floatFinite _
         · exact bifError_floatFinite _)
      | (unfold bitSizeOutcome; split
         · exact sizeOutcome_floatFinite _
         · exact bifError_floatFinite _)
      | (unfold sqrtOutcome; repeat' split
         all_goals first
           | exact bifError_floatFinite _
           | (unfold sqrtOfDouble; split
              · rename_i ok
                exact .floatBits (finiteBits_ofBitVec (Sim.F64.sqrtWord_finite ok.1))
              · exact bifError_floatFinite _))
      | (unfold truncOutcome; repeat' split
         all_goals first | exact bifError_floatFinite _ | exact intOutcome_floatFinite _)
      | (unfold bnotOutcome; split
         · exact intOutcome_floatFinite _
         · exact bifError_floatFinite _)

/-- The float branch of mixed arithmetic checks its result. -/
theorem mixedFloat_floatFinite {op : FloatOp} {a b value : FullVal}
    (h : mixedFloat op a b = some value) : value.FloatFinite := by
  unfold mixedFloat at h
  split at h
  · dsimp only at h
    split at h
    · rename_i finite
      cases h
      exact .floatBits (finiteBits_ofBitVec finite)
    · cases h
  · cases h

/-- An integer converts to a finite double: a small by `Sim.F64.ofSigned_finite`, a bignum by the check. -/
theorem integerFloatBits_finite {value : Int} {bits : UInt64}
    (h : integerFloatBits value = some bits) : FiniteBits bits := by
  unfold integerFloatBits at h
  split at h
  · cases h
    exact finiteBits_ofBitVec (Sim.F64.ofSigned_finite _)
  · dsimp only at h
    split at h
    · rename_i finite
      cases h
      exact finiteBits_ofBitVec finite
    · cases h

theorem arithClass_floatFinite {v : FullVal} (h : v.FloatFinite) :
    (∀ r, arithClass (some v) = .ok r → r.FloatFinite) ∧
      ∀ e, arithClass (some v) = .error e → e.FloatFinite := by
  cases v with
  | int n =>
    simp only [arithClass]
    split
    · exact ⟨fun r hr => (by cases hr; exact .int n), fun e he => (by cases he)⟩
    · exact ⟨fun r hr => (by cases hr), fun e he => by cases he; exact ⟨.atom _, .nil⟩⟩
  | _ => exact ⟨fun r hr => (by cases hr; exact h), fun e he => (by cases he)⟩

theorem mixedArithmetic_floatFinite {op : FloatOp} {f : Int → Int → Int} {a b v : FullVal}
    (h : mixedArithmetic op f a b = some v) : v.FloatFinite := by
  unfold mixedArithmetic at h
  split at h
  · cases h; exact .int _
  · exact mixedFloat_floatFinite h

theorem arithBifOutcome_floatFinite (op : I64Op) (args : List FullVal) :
    (arithBifOutcome op args).FloatFinite := by
  unfold arithBifOutcome
  split
  · rename_i a b
    cases h : mixedArithmetic op.floatOp op.eval a b with
    | none => exact bifError_floatFinite _
    | some v =>
      obtain ⟨good, bad⟩ := arithClass_floatFinite (mixedArithmetic_floatFinite h)
      split
      · rename_i heq; exact good _ heq
      · rename_i heq; exact bad _ heq
  · exact bifError_floatFinite _

theorem typedBifOutcome_floatFinite (typed : TypedBif) {args : List FullVal}
    (h : ∀ a ∈ args, a.FloatFinite) : (typedBifOutcome typed args).FloatFinite := by
  have badmap : ∀ v ∈ args, (badmapError v).FloatFinite := fun v hv =>
    ⟨.tuple (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                rintro _ (rfl | rfl); exacts [.atom _, h _ hv]), .nil⟩
  have rounding : ∀ r, (roundingOutcome r args).FloatFinite := by
    intro r
    unfold roundingOutcome
    split
    · exact .int _
    · split
      · exact .int _
      · exact bifError_floatFinite _
    · exact bifError_floatFinite _
  cases typed <;> simp only [typedBifOutcome]
  · unfold mapSizeOutcome
    split
    · exact .int _
    · exact badmap _ (by simp)
    · exact bifError_floatFinite _
  · unfold isMapKeyOutcome
    split
    · exact .atom _
    · exact badmap _ (by simp)
    · exact bifError_floatFinite _
  all_goals exact rounding _

theorem pureOutcome_floatFinite {table : List String} {modAtom funAtom : Nat} {args : List FullVal}
    {outcome : BifOutcome} (h : ∀ a ∈ args, a.FloatFinite)
    (pure : pureOutcome table modAtom funAtom args = some outcome) : outcome.FloatFinite := by
  unfold pureOutcome at pure
  split at pure
  · cases pure; exact inlineBifOutcome_floatFinite _ h
  · split at pure
    · cases pure; exact arithBifOutcome_floatFinite _ args
    · obtain ⟨typed, -, rfl⟩ := Option.map_eq_some_iff.mp pure
      exact typedBifOutcome_floatFinite typed h

end PureBif

end BeamcProofs.Spec
