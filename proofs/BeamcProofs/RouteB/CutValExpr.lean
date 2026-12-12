import BeamcProofs.SsaSym.Pure

/-!
# Route B cut invariants (G2): what a `ValExpr` denotes

A cut certificate (`opt_verify::cut`, cutsim interface v0.2 §2) states, at each cut pair, how
the values of the pass output `g` relate to those of the input `f`: `g` value `v` holds
`ValExpr e`, a value computed from `f`'s values. `ValExpr.denote` is that value, given `f`'s
register reads `σF` (`none`: the value is not defined there).

Every branch is the success branch of the `Prim.eval` row `g` executes to produce the value
(`Spec/FullPrim.lean`: `unboxI64`, `boxI64`, `floatUnbox`, `floatBox`, `tupleGet`), so

* `g` executing that row on a value related by the invariant produces the denoted value
  (`*_step`), and
* boxing an unboxed value gives back `f`'s term (`box_unbox_*`): at a barrier (call, return,
  send) the term `g` passes is the one `f` passes.

The process plays no part: the relation for `MatchCtx` (bsm) carries a process relation and is
stated with the cut invariant itself, not here.
-/

namespace BeamcProofs.RouteB.Cut

open Spec FullMachine SsaSym

/-- A leaf of a `CutCert.pure` node (`opt_verify::cut::Leaf`). -/
inductive Leaf where
  | fval (v : Nat)
  | node (n : Nat)
  | int (n : Int)
  | absent
  deriving Repr, DecidableEq

/-- `CutCert.pure` node `op(a, b)`: an `ssa_sym` `OP_*` value operation (`SsaSym.evalOp`). -/
structure PureNode where
  op : Nat
  a : Leaf
  b : Leaf
  deriving Repr, DecidableEq

/-- `opt_verify::cut::ValExpr`, with the box / unbox pairs split by representation. -/
inductive ValExpr where
  | val (v : Nat)
  | unboxI64 (v : Nat)
  | boxI64 (v : Nat)
  | unboxF64 (v : Nat)
  | boxF64 (v : Nat)
  /-- The constant `f`'s defining instruction of `v` denotes. -/
  | const (v : Nat)
  | tupleField (v k : Nat)
  /-- Node `n` of `CutCert.pure`. -/
  | pure (n : Nat)
  /-- A match context started from `v` (bsm); related through the process, not by value. -/
  | matchCtx (v : Nat)
  deriving Repr, DecidableEq

/-- What a cut invariant is evaluated against: `f`'s register reads, the constants `f`'s
constant instructions define, and the certificate's pure nodes. -/
structure Ctx where
  σF : Nat → Option FullVal
  const : Nat → Option FullVal
  pure : List PureNode

/-! ## Representation changes, as `Prim.eval` performs them -/

def unboxI64Val : FullVal → Option FullVal
  | .int n => if fixMin ≤ n ∧ n ≤ fixMax then some (.i64 (Int64.ofInt n)) else none
  | _ => none

def boxI64Val : FullVal → Option FullVal
  | .i64 x => some (.int x.toInt)
  | _ => none

def unboxF64Val : FullVal → Option FullVal
  | .floatBits b => some (.f64 b)
  | _ => none

def boxF64Val : FullVal → Option FullVal
  | .f64 b => some (.floatBits b)
  | _ => none

def tupleFieldVal (k : Nat) : FullVal → Option FullVal
  | .tuple es => es[k]?
  | _ => none

/-! ## Pure nodes -/

/-- Node `n` of `nodes`; leaves `node m` may only name earlier nodes (`m < n`). -/
def pureDenote (σF : Nat → Option FullVal) (nodes : List PureNode) (n : Nat) : Option FullVal :=
  match nodes[n]? with
  | none => none
  | some node =>
    let leaf : Leaf → Option (Option FullVal) := fun
      | .fval v => some (σF v)
      | .int i => some (some (.int i))
      | .absent => none
      | .node m => if m < n then some (pureDenote σF nodes m) else some none
    match leaf node.a with
    | some (some a) =>
      match node.b with
      | .absent => evalOp node.op a none
      | b =>
        match leaf b with
        | some (some vb) => evalOp node.op a (some vb)
        | _ => none
    | _ => none
termination_by n
decreasing_by assumption

def ValExpr.denote (c : Ctx) : ValExpr → Option FullVal
  | .val v => c.σF v
  | .unboxI64 v => c.σF v >>= unboxI64Val
  | .boxI64 v => c.σF v >>= boxI64Val
  | .unboxF64 v => c.σF v >>= unboxF64Val
  | .boxF64 v => c.σF v >>= boxF64Val
  | .const v => c.const v
  | .tupleField v k => c.σF v >>= tupleFieldVal k
  | .pure n => pureDenote c.σF c.pure n
  | .matchCtx _ => none

/-- Expressions related by value; `matchCtx` is related through the process. -/
def ValExpr.byValue : ValExpr → Bool
  | .matchCtx _ => false
  | _ => true

/-! ## Inversion: a defined denotation fixes the shape of `f`'s value -/

theorem unboxI64_defined {c : Ctx} {v : Nat} {x : FullVal}
    (h : (ValExpr.unboxI64 v).denote c = some x) :
    ∃ n, c.σF v = some (.int n) ∧ fixMin ≤ n ∧ n ≤ fixMax ∧ x = .i64 (Int64.ofInt n) := by
  simp only [ValExpr.denote] at h
  cases hv : c.σF v with
  | none => simp [hv] at h
  | some w =>
    rw [hv] at h
    cases w <;> simp only [Option.bind_eq_bind, Option.bind_some, unboxI64Val,
      reduceCtorEq] at h
    rename_i n
    by_cases r : fixMin ≤ n ∧ n ≤ fixMax
    · rw [if_pos r] at h
      exact ⟨n, rfl, r.1, r.2, (Option.some.inj h).symm⟩
    · rw [if_neg r] at h
      cases h

theorem boxI64_defined {c : Ctx} {v : Nat} {x : FullVal}
    (h : (ValExpr.boxI64 v).denote c = some x) :
    ∃ y : Int64, c.σF v = some (.i64 y) ∧ x = .int y.toInt := by
  simp only [ValExpr.denote] at h
  cases hv : c.σF v with
  | none => simp [hv] at h
  | some w =>
    rw [hv] at h
    cases w <;> simp only [Option.bind_eq_bind, Option.bind_some, boxI64Val,
      reduceCtorEq] at h
    exact ⟨_, rfl, (Option.some.inj h).symm⟩

theorem unboxF64_defined {c : Ctx} {v : Nat} {x : FullVal}
    (h : (ValExpr.unboxF64 v).denote c = some x) :
    ∃ b, c.σF v = some (.floatBits b) ∧ x = .f64 b := by
  simp only [ValExpr.denote] at h
  cases hv : c.σF v with
  | none => simp [hv] at h
  | some w =>
    rw [hv] at h
    cases w <;> simp only [Option.bind_eq_bind, Option.bind_some, unboxF64Val,
      reduceCtorEq] at h
    exact ⟨_, rfl, (Option.some.inj h).symm⟩

theorem boxF64_defined {c : Ctx} {v : Nat} {x : FullVal}
    (h : (ValExpr.boxF64 v).denote c = some x) :
    ∃ b, c.σF v = some (.f64 b) ∧ x = .floatBits b := by
  simp only [ValExpr.denote] at h
  cases hv : c.σF v with
  | none => simp [hv] at h
  | some w =>
    rw [hv] at h
    cases w <;> simp only [Option.bind_eq_bind, Option.bind_some, boxF64Val,
      reduceCtorEq] at h
    exact ⟨_, rfl, (Option.some.inj h).symm⟩

theorem tupleField_defined {c : Ctx} {v k : Nat} {x : FullVal}
    (h : (ValExpr.tupleField v k).denote c = some x) :
    ∃ es, c.σF v = some (.tuple es) ∧ es[k]? = some x := by
  simp only [ValExpr.denote] at h
  cases hv : c.σF v with
  | none => simp [hv] at h
  | some w =>
    rw [hv] at h
    cases w <;> simp only [Option.bind_eq_bind, Option.bind_some, tupleFieldVal,
      reduceCtorEq] at h
    exact ⟨_, rfl, h⟩

/-! ## Forward: `f`'s value of the right shape gives the denotation -/

theorem unboxI64_denote {c : Ctx} {v : Nat} {n : Int} (read : c.σF v = some (.int n))
    (lo : fixMin ≤ n) (hi : n ≤ fixMax) :
    (ValExpr.unboxI64 v).denote c = some (.i64 (Int64.ofInt n)) := by
  simp only [ValExpr.denote, read, Option.bind_eq_bind, Option.bind_some, unboxI64Val]
  exact if_pos ⟨lo, hi⟩

theorem unboxF64_denote {c : Ctx} {v : Nat} {b : UInt64} (read : c.σF v = some (.floatBits b)) :
    (ValExpr.unboxF64 v).denote c = some (.f64 b) := by
  simp only [ValExpr.denote, read, Option.bind_eq_bind, Option.bind_some, unboxF64Val]

theorem tupleField_denote {c : Ctx} {v k : Nat} {es : List FullVal}
    (read : c.σF v = some (.tuple es)) : (ValExpr.tupleField v k).denote c = es[k]? := by
  simp only [ValExpr.denote, read, Option.bind_eq_bind, Option.bind_some, tupleFieldVal]

/-! ## Barriers: boxing an unboxed value gives back `f`'s term -/

/-- A fixnum's `I64` boxes back to the fixnum. -/
theorem box_unbox_i64 {n : Int} (lo : fixMin ≤ n) (hi : n ≤ fixMax) :
    (unboxI64Val (.int n) >>= boxI64Val) = some (.int n) := by
  simp only [unboxI64Val, if_pos (And.intro lo hi), Option.bind_eq_bind, Option.bind_some,
    boxI64Val]
  have lo' : -(2 ^ 63 : Int) ≤ n := by simp only [fixMin] at lo; omega
  have hi' : n < 2 ^ 63 := by simp only [fixMax] at hi; omega
  rw [Int64.toInt_ofInt_of_le lo' hi']

/-- A `g` value related to `unboxI64 v` boxes back to `f`'s value of `v`. -/
theorem box_of_unboxI64 {c : Ctx} {v : Nat} {x : FullVal}
    (h : (ValExpr.unboxI64 v).denote c = some x) : (boxI64Val x).bind some = c.σF v := by
  obtain ⟨n, read, lo, hi, rfl⟩ := unboxI64_defined h
  have := box_unbox_i64 lo hi
  simp only [unboxI64Val, if_pos (And.intro lo hi), Option.bind_eq_bind, Option.bind_some] at this
  simp only [this, read, Option.bind_some]

/-- A float's `F64` boxes back to the float. -/
theorem box_unbox_f64 (b : UInt64) :
    (unboxF64Val (.floatBits b) >>= boxF64Val) = some (.floatBits b) := rfl

theorem box_of_unboxF64 {c : Ctx} {v : Nat} {x : FullVal}
    (h : (ValExpr.unboxF64 v).denote c = some x) : (boxF64Val x).bind some = c.σF v := by
  obtain ⟨b, read, rfl⟩ := unboxF64_defined h
  simp only [boxF64Val, read, Option.bind_some]

/-! ## `g`'s rows produce the denoted value -/

/-- `UnboxI64` in `g` on the term `f` holds gives the denotation of `unboxI64 v`, and fails
exactly when the denotation is undefined. -/
theorem unboxI64_step (runtime : Runtime World) (caller : Nat) (process : Process World)
    {c : Ctx} {v : Nat} {w : FullVal} (read : c.σF v = some w) :
    match (ValExpr.unboxI64 v).denote c with
    | some x => Prim.eval runtime caller process .unboxI64 [w] = .values [x] process []
    | none => ∃ exc, Prim.eval runtime caller process .unboxI64 [w] = .failed exc process [] := by
  rw [eval_pure .unboxI64 rfl]
  simp only [ValExpr.denote, read, Option.bind_eq_bind, Option.bind_some]
  cases w
  case int n =>
    simp only [unboxI64Val, pureEval]
    by_cases r : fixMin ≤ n ∧ n ≤ fixMax
    · simp only [if_pos r, PureOutcome.at]
    · simp only [if_neg r, PureOutcome.at]; exact ⟨_, rfl⟩
  all_goals exact ⟨_, rfl⟩

/-- `BoxI64` in `g` on the `I64` `f` holds gives the denotation of `boxI64 v`. -/
theorem boxI64_step (runtime : Runtime World) (caller : Nat) (process : Process World)
    {c : Ctx} {v : Nat} {y : Int64} (read : c.σF v = some (.i64 y)) :
    (ValExpr.boxI64 v).denote c = some (.int y.toInt) ∧
      Prim.eval runtime caller process .boxI64 [.i64 y] = .values [.int y.toInt] process [] := by
  refine ⟨?_, rfl⟩
  simp only [ValExpr.denote, read, Option.bind_eq_bind, Option.bind_some, boxI64Val]

/-- `FloatUnbox` in `g` on the float `f` holds gives the denotation of `unboxF64 v`. -/
theorem unboxF64_step (runtime : Runtime World) (caller : Nat) (process : Process World)
    {c : Ctx} {v : Nat} {b : UInt64} (read : c.σF v = some (.floatBits b)) :
    (ValExpr.unboxF64 v).denote c = some (.f64 b) ∧
      Prim.eval runtime caller process .floatUnbox [.floatBits b] = .values [.f64 b] process [] :=
  ⟨unboxF64_denote read, rfl⟩

/-- `FloatBox` in `g` on the `F64` `f` holds gives the denotation of `boxF64 v`. -/
theorem boxF64_step (runtime : Runtime World) (caller : Nat) (process : Process World)
    {c : Ctx} {v : Nat} {b : UInt64} (read : c.σF v = some (.f64 b)) :
    (ValExpr.boxF64 v).denote c = some (.floatBits b) ∧
      Prim.eval runtime caller process .floatBox [.f64 b] = .values [.floatBits b] process [] := by
  refine ⟨?_, rfl⟩
  simp only [ValExpr.denote, read, Option.bind_eq_bind, Option.bind_some, boxF64Val]

/-- `TupleGet k` in `g` on the tuple `f` holds gives the denotation of `tupleField v k`. -/
theorem tupleField_step (runtime : Runtime World) (caller : Nat) (process : Process World)
    {c : Ctx} {v k : Nat} {es : List FullVal} {x : FullVal}
    (read : c.σF v = some (.tuple es)) (field : es[k]? = some x) :
    (ValExpr.tupleField v k).denote c = some x ∧
      Prim.eval runtime caller process (.tupleGet k) [.tuple es] = .values [x] process [] := by
  refine ⟨by rw [tupleField_denote read, field], ?_⟩
  rw [eval_pure (.tupleGet k) rfl]
  simp only [pureEval, field, PureOutcome.at]

end BeamcProofs.RouteB.Cut
