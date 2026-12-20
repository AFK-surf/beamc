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

/-- **No foreign fun**: no subterm is an export fun or a `.legacy` fun (local closures, which a
program builds only with its own `MakeFun`, are allowed). Name-free: it implies `ApplyFree` over
any atom table (`NoForeignFun.applyFree`). What a process starts with at a boot
(`ExportBoot.entered_noForeignFun`, META-LOAD): the root process's arguments come from argv
(binaries, atoms, lists of them), its mailbox is new. -/
inductive FullVal.NoForeignFun : FullVal → Prop where
  | int (n : Int) : FullVal.NoForeignFun (.int n)
  | floatBits (bits : UInt64) : FullVal.NoForeignFun (.floatBits bits)
  | atom (id : Nat) : FullVal.NoForeignFun (.atom id)
  | nil : FullVal.NoForeignFun .nil
  | cons {head tail : FullVal} : FullVal.NoForeignFun head → FullVal.NoForeignFun tail →
      FullVal.NoForeignFun (.cons head tail)
  | tuple {elems : List FullVal} : (∀ value ∈ elems, FullVal.NoForeignFun value) →
      FullVal.NoForeignFun (.tuple elems)
  | bitstring (slice : BitSlice) : FullVal.NoForeignFun (.bitstring slice)
  | map {entries : List (FullVal × FullVal)} :
      (∀ entry ∈ entries, FullVal.NoForeignFun entry.1) →
      (∀ entry ∈ entries, FullVal.NoForeignFun entry.2) →
      FullVal.NoForeignFun (.map entries)
  | localFn {modAtom index arity : Nat} {env : List FullVal} :
      (∀ value ∈ env, FullVal.NoForeignFun value) →
      FullVal.NoForeignFun (.fn (.local modAtom index arity) env)
  | record {modAtom nameAtom : Nat} {visibility : RecordVisibility}
      {fields : List (Nat × FullVal)} : (∀ field ∈ fields, FullVal.NoForeignFun field.2) →
      FullVal.NoForeignFun (.record modAtom nameAtom visibility fields)
  | pid (identity : EntityId) : FullVal.NoForeignFun (.pid identity)
  | port (identity : EntityId) : FullVal.NoForeignFun (.port identity)
  | ref (identity : EntityId) : FullVal.NoForeignFun (.ref identity)
  | matchCtx (address : Nat) : FullVal.NoForeignFun (.matchCtx address)
  | rawStacktrace {cls : ExcClass} {stacktrace : FullVal} :
      FullVal.NoForeignFun stacktrace → FullVal.NoForeignFun (.rawStacktrace cls stacktrace)
  | i64 (value : Int64) : FullVal.NoForeignFun (.i64 value)
  | f64 (bits : UInt64) : FullVal.NoForeignFun (.f64 bits)
  | bool (value : Bool) : FullVal.NoForeignFun (.bool value)

theorem FullVal.NoForeignFun.applyFree {names : Nat → String} :
    ∀ {v : FullVal}, v.NoForeignFun → v.ApplyFree names
  | _, .int n => .int n
  | _, .floatBits b => .floatBits b
  | _, .atom a => .atom a
  | _, .nil => .nil
  | _, .cons h t => .cons h.applyFree t.applyFree
  | _, .tuple h => .tuple fun x hx => (h x hx).applyFree
  | _, .bitstring s => .bitstring s
  | _, .map h1 h2 => .map (fun e he => (h1 e he).applyFree) (fun e he => (h2 e he).applyFree)
  | _, .localFn h => .localFn fun x hx => (h x hx).applyFree
  | _, .record h => .record fun f hf => (h f hf).applyFree
  | _, .pid e => .pid e
  | _, .port e => .port e
  | _, .ref e => .ref e
  | _, .matchCtx a => .matchCtx a
  | _, .rawStacktrace h => .rawStacktrace h.applyFree
  | _, .i64 v => .i64 v
  | _, .f64 v => .f64 v
  | _, .bool v => .bool v

section
variable {names : Nat → String}

@[simp] theorem af_leaf_int (n : Int) : FullVal.ApplyFree names (.int n) ↔ True := ⟨fun _ => trivial, fun _ => .int n⟩
@[simp] theorem af_leaf_float (b : UInt64) : FullVal.ApplyFree names (.floatBits b) ↔ True := ⟨fun _ => trivial, fun _ => .floatBits b⟩
@[simp] theorem af_leaf_atom (a : Nat) : FullVal.ApplyFree names (.atom a) ↔ True := ⟨fun _ => trivial, fun _ => .atom a⟩
@[simp] theorem af_leaf_nil : FullVal.ApplyFree names .nil ↔ True := ⟨fun _ => trivial, fun _ => .nil⟩
@[simp] theorem af_leaf_bits (b : BitSlice) : FullVal.ApplyFree names (.bitstring b) ↔ True := ⟨fun _ => trivial, fun _ => .bitstring b⟩
@[simp] theorem af_leaf_pid (e : EntityId) : FullVal.ApplyFree names (.pid e) ↔ True := ⟨fun _ => trivial, fun _ => .pid e⟩
@[simp] theorem af_leaf_port (e : EntityId) : FullVal.ApplyFree names (.port e) ↔ True := ⟨fun _ => trivial, fun _ => .port e⟩
@[simp] theorem af_leaf_ref (e : EntityId) : FullVal.ApplyFree names (.ref e) ↔ True := ⟨fun _ => trivial, fun _ => .ref e⟩
@[simp] theorem af_leaf_ctx (a : Nat) : FullVal.ApplyFree names (.matchCtx a) ↔ True := ⟨fun _ => trivial, fun _ => .matchCtx a⟩
@[simp] theorem af_leaf_i64 (v : Int64) : FullVal.ApplyFree names (.i64 v) ↔ True := ⟨fun _ => trivial, fun _ => .i64 v⟩
@[simp] theorem af_leaf_f64 (v : UInt64) : FullVal.ApplyFree names (.f64 v) ↔ True := ⟨fun _ => trivial, fun _ => .f64 v⟩
@[simp] theorem af_leaf_bool (v : Bool) : FullVal.ApplyFree names (.bool v) ↔ True := ⟨fun _ => trivial, fun _ => .bool v⟩
@[simp] theorem af_cons_iff (a b : FullVal) :
    FullVal.ApplyFree names (.cons a b) ↔ a.ApplyFree names ∧ b.ApplyFree names :=
  ⟨fun h => by cases h; constructor <;> assumption, fun ⟨h1, h2⟩ => .cons h1 h2⟩
@[simp] theorem af_tuple_iff (l : List FullVal) :
    FullVal.ApplyFree names (.tuple l) ↔ ∀ x ∈ l, x.ApplyFree names :=
  ⟨fun h => by cases h; assumption, fun h => .tuple h⟩
@[simp] theorem af_map_iff (l : List (FullVal × FullVal)) :
    FullVal.ApplyFree names (.map l) ↔
      (∀ e ∈ l, e.1.ApplyFree names) ∧ ∀ e ∈ l, e.2.ApplyFree names :=
  ⟨fun h => by cases h; constructor <;> assumption, fun ⟨h1, h2⟩ => .map h1 h2⟩
@[simp] theorem af_record_iff (m n : Nat) (v : RecordVisibility) (l : List (Nat × FullVal)) :
    FullVal.ApplyFree names (.record m n v l) ↔ ∀ f ∈ l, f.2.ApplyFree names :=
  ⟨fun h => by cases h; assumption, fun h => .record h⟩
@[simp] theorem af_raw_iff (c : ExcClass) (t : FullVal) :
    FullVal.ApplyFree names (.rawStacktrace c t) ↔ t.ApplyFree names :=
  ⟨fun h => by cases h; assumption, fun h => .rawStacktrace h⟩

end

end BeamcProofs.Spec
