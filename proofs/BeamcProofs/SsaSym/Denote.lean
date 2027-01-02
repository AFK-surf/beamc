import BeamcProofs.SsaSym.Mirror
import BeamcProofs.Spec.FullSsaSpec

/-!
# Denotation of symbolic values

`denote ar E i` is the `FullVal` that arena node `i` stands for under the environment `E`
(`⟦·⟧`). The denotation reads no runtime, process or module state. The only inputs are
the values of SSA values (`E.val`), effect results (`E.fresh`) and the literal pool
(`E.literal`). Operation nodes are interpreted through `pureEval`, which is
`Prim.eval` restricted to the value-numberable primitives with the process removed
(`SsaSym/Pure.lean`, `eval_pure`, relates the two).
-/

namespace BeamcProofs.SsaSym

open Spec FullMachine

/-- What the symbols of one function's arena range over. -/
structure Env where
  /-- `Val(v)`: the value of SSA value `v` (`regs (slot entry v)` in the lowered code). -/
  val : Nat → Option FullVal
  /-- `Fresh(k)`: the result of the `k`-th effect on the path. -/
  fresh : Nat → Option FullVal := fun _ => none
  /-- `LitC(n)`: literal-pool node `n` (`CoreToFullSsa.Link.literal`). -/
  literal : Nat → Option FullVal := fun _ => none
  /-- The atom names the term order reads (`CoreToFullSsa.ExtCtx.names`), for `OP_CMP`. -/
  names : List String := []
  /-- The atom that starts a raw stack trace in memory (`Sim.ConstArea.rawMark`). -/
  rawMark : Nat := 0

/-- `Prim.eval` outcome of a primitive that neither reads nor changes the process. -/
inductive PureOutcome where
  | values (values : List FullVal)
  | failed (exception : Exception)
  | malformed

def PureOutcome.at (process : Process World) : PureOutcome → PrimOutcome World
  | .values vs => .values vs process
  | .failed exc => .failed exc process
  | .malformed => .malformed

def badarithExc : Exception := ⟨.error, .atom atomBadarith, .nil⟩

def systemLimitExc : Exception := ⟨.error, .atom atomSystemLimit, .nil⟩

/-- The outcome of mixed arithmetic, as `Spec.arithOutcome`. -/
def pureArithOutcome : Option FullVal → PureOutcome
  | some (.int r) => if intFits r then .values [.int r] else .failed systemLimitExc
  | some value => .values [value]
  | none => .failed badarithExc

/-- Mixed integer and float arithmetic, as `Spec.mixedArithmetic` and `Spec.arithOutcome`. -/
def pureArith (op : FloatOp) (f : Int → Int → Int) : List FullVal → PureOutcome
  | [a, b] => pureArithOutcome (mixedArithmetic op f a b)
  | _ => .malformed

def pureDivRem (rem raw : Bool) : List FullVal → PureOutcome
  | [.int lhs, .int rhs] =>
    if raw then .malformed
    else if rhs = 0 then .failed badarithExc
    else .values [.int (if rem then lhs.tmod rhs else lhs.tdiv rhs)]
  | [.i64 lhs, .i64 rhs] =>
    if !raw then .malformed
    else if rhs.toInt = 0 ∨
      (rem = false ∧ lhs.toInt = Int64.minValue.toInt ∧ rhs.toInt = -1) then
      .failed badarithExc
    else
      let result := if rem then lhs.toInt.tmod rhs.toInt else lhs.toInt.tdiv rhs.toInt
      .values [.i64 (Int64.ofInt result)]
  | [_, _] => if raw then .malformed else .failed badarithExc
  | _ => .malformed

/-- `Prim.eval` on the value-numberable primitives (`Prim.valueNumberable`), without the
process. Every other primitive is `malformed` here. -/
def pureEval : Prim → List FullVal → PureOutcome
  | .move, [value] => .values [value]
  | .add, args => pureArith .add (· + ·) args
  | .sub, args => pureArith .sub (· - ·) args
  | .mul, args => pureArith .mul (· * ·) args
  | .intDiv raw, args => pureDivRem false raw args
  | .intRem raw, args => pureDivRem true raw args
  | .unboxI64, [.int value] =>
    if fixMin ≤ value ∧ value ≤ fixMax then .values [.i64 (Int64.ofInt value)]
    else .failed ⟨.error, .atom atomBadarg, .nil⟩
  | .unboxI64, [_] => .failed ⟨.error, .atom atomBadarg, .nil⟩
  | .isFloat boxed, [.floatBits _] => .values [FullVal.ofBool boxed true]
  | .isFloat boxed, [_] => .values [FullVal.ofBool boxed false]
  | .floatUnbox, [.floatBits bits] => .values [.f64 bits]
  | .floatUnbox, [_] => .failed ⟨.error, .atom atomBadarith, .nil⟩
  | .floatFromTerm, [.floatBits bits] => .values [.f64 bits]
  | .floatFromTerm, [.int value] =>
    match integerFloatBits value with
    | some bits => .values [.f64 bits]
    | none => .failed badarithExc
  | .floatFromTerm, [_] => .failed badarithExc
  | .checkedI64 op, [.i64 a, .i64 b] =>
    let result := op.eval a.toInt b.toInt
    if Int64.minValue.toInt ≤ result ∧ result ≤ Int64.maxValue.toInt then
      .values [.i64 (Int64.ofInt result)]
    else .failed badarithExc
  | .wrapI64 op, [.i64 a, .i64 b] => .values [.i64 (Int64.ofInt (op.eval a.toInt b.toInt))]
  | .cmpI64Lt, [.i64 a, .i64 b] => .values [.bool (decide (a < b))]
  | .cmpI64Eq, [.i64 a, .i64 b] => .values [.bool (a == b)]
  | .cmpI64LtTerm, [.i64 a, .i64 b] => .values [.atom (if a < b then atomTrue else atomFalse)]
  | .cmpI64EqTerm, [.i64 a, .i64 b] => .values [.atom (if a == b then atomTrue else atomFalse)]
  | .tupleGet index, [.tuple values] =>
    match values[index]? with
    | some value => .values [value]
    | none => .malformed
  | .consHead, [.cons head _] => .values [head]
  | .consTail, [.cons _ tail] => .values [tail]
  | .fixnumChecked op, [a, b] =>
    match fixnumArith op a b with
    | some value => .values [value]
    | none => .failed badarithExc
  | _, _ => .malformed

/-- The primitive and argument list an `Op(o, a, b)` node stands for, given the values
of its operands (`b` absent for unary operations). The codes are `OP_*` in `Mirror.lean`. -/
def opRow (o : Nat) (a : FullVal) (b : Option FullVal) : Option (Prim × List FullVal) :=
  match o, b with
  | 1, some b => some (.add, [a, b])
  | 2, some b => some (.sub, [a, b])
  | 3, some b => some (.checkedI64 .add, [a, b])
  | 4, some b => some (.checkedI64 .sub, [a, b])
  | 5, some b => some (.cmpI64Eq, [a, b])
  | 6, some b => some (.cmpI64Lt, [a, b])
  | 7, some (.int i) => if 0 ≤ i then some (.tupleGet i.toNat, [a]) else none
  | 8, none => some (.consHead, [a])
  | 9, none => some (.consTail, [a])
  | 12, some b => some (.checkedI64 .mul, [a, b])
  | 13, some b => some (.mul, [a, b])
  | 19, some b => some (.wrapI64 .add, [a, b])
  | 20, some b => some (.wrapI64 .sub, [a, b])
  | 21, some b => some (.wrapI64 .mul, [a, b])
  | _, _ => none

/-! The literal codes in `opRow` are the `OP_*` constants of `Mirror.lean`. -/
example : OP_ADD_TERM = 1 := rfl
example : OP_SUB_TERM = 2 := rfl
example : OP_ADD_I64 = 3 := rfl
example : OP_SUB_I64 = 4 := rfl
example : OP_EQ_I64 = 5 := rfl
example : OP_LT_I64 = 6 := rfl
example : OP_TUPLE_GET = 7 := rfl
example : OP_CONS_HEAD = 8 := rfl
example : OP_CONS_TAIL = 9 := rfl
example : OP_MUL_I64 = 12 := rfl
example : OP_MUL_TERM = 13 := rfl

/-- Value of a successful `Op` (`none` when the operation fails or is ill-typed). -/
def evalOp (o : Nat) (a : FullVal) (b : Option FullVal) : Option FullVal :=
  match opRow o a b with
  | some (p, args) =>
    match pureEval p args with
    | .values [v] => some v
    | _ => none
  | none => none

/-- Truth value of `Fails(o, a, b)` (`none` when the operation is ill-typed). -/
def failsOp (o : Nat) (a : FullVal) (b : Option FullVal) : Option Bool :=
  match opRow o a b with
  | some (p, args) =>
    match pureEval p args with
    | .values [_] => some false
    | .failed _ => some true
    | _ => none
  | none => none

/-- The exception a failing operation raises: `badarith`, or `system_limit` for an integer
result that is not a term (`badarith` when it does not fail). -/
def failExc (o : Nat) (a : FullVal) (b : Option FullVal) : Exception :=
  match opRow o a b with
  | some (p, args) =>
    match pureEval p args with
    | .failed exc => exc
    | _ => badarithExc
  | none => badarithExc


/-! ### Operations outside the mirror (CUT-SWITCH rule 8)

The codes `instr_sym` interns beyond the mirror's: `Prim` tests and comparisons (raw `.bool`,
the Bool lane), the tuple and cons constructors, the I64 / F64 boxing rows, and `OP_BOX_BOOL`,
which boxes a Boolean for a `Term` destination. Their meaning is the value the `CoreToFullSsa`
extended row computes (`ExtPrim.eval`, `Prim.eval`), read off at the value level. -/

/-- `OP_BOX_BOOL`: a Boolean boxed as the atom `true` / `false` (P1, 12-14). -/
def OP_BOX_BOOL : Nat := 30

/-- The elements of a proper list. -/
def listVals : FullVal → Option (List FullVal)
  | .nil => some []
  | .cons h t => (listVals t).map (h :: ·)
  | _ => none

/-- `OP_TYPE_TEST + t` with `t` the Rust `type_test_code`: the test the row lowers to
(`CoreToFullSsa.prim`, `primExt`, `testPrim`). -/
def typeTestVal (t : Nat) (v : FullVal) : Option Bool :=
  match t with
  | 0 => TypeTest.check .integer [v]
  | 1 => some (match v with | .floatBits _ => true | _ => false)
  | 2 => TypeTest.check .number [v]
  | 3 => some (match v with | .atom _ => true | _ => false)
  | 4 => TypeTest.check .pid [v]
  | 5 => TypeTest.check .reference [v]
  | 6 => TypeTest.check .port [v]
  | 7 => some (match v with | .nil => true | _ => false)
  | 8 => TypeTest.check .binary [v]
  | 9 => TypeTest.check .bitstring [v]
  | 10 => TypeTest.check .list [v]
  | 11 => some (match v with | .cons _ _ => true | _ => false)
  | 12 => some (match v with | .tuple _ => true | _ => false)
  | 13 => some (match v with | .map _ => true | _ => false)
  | 14 => TypeTest.check .function [v]
  | 15 => TypeTest.check .boolean [v]
  | 16 => TypeTest.check .anyNativeRecord [v]
  | _ => none

/-- `OP_CMP + c` with `c` the Rust `cmp_code`. -/
def cmpOfCode : Nat → Option FullSsa.ExtCmp
  | 0 => some .eqExact
  | 1 => some .neExact
  | 2 => some .eq
  | 3 => some .ne
  | 4 => some .lt
  | 5 => some .ge
  | _ => none

/-- `IsTaggedTuple`'s parameter word `(arity << 32 | tag) as i64`, unpacked. -/
def unpackTag (w : Int) : Nat × Nat :=
  let u := (w % 2 ^ 64).toNat
  (u / 2 ^ 32, u % 2 ^ 32)

/-- `extEval`'s arms, one function per code (so each has plain equation lemmas). -/
def ext10 : FullVal → Option FullVal → Option FullVal
  | .tuple fs, some (.int n) => if 0 ≤ n then some (.bool (fs.length == n.toNat)) else none
  | _, _ => none

def ext11 (a : FullVal) : Option FullVal → Option FullVal
  | some (.int w) => (TypeTest.check (.taggedTuple (unpackTag w).1 (unpackTag w).2) [a]).map .bool
  | _ => none

def ext14 : FullVal → Option FullVal → Option FullVal
  | .int n, none => if n = 0 then some (.tuple []) else none
  | .int n, some l =>
    (listVals l).bind fun xs => if (xs.length : Int) = n then some (.tuple xs) else none
  | _, _ => none

def ext15 (a : FullVal) : Option FullVal → Option FullVal
  | some y => some (.cons a y)
  | none => none

def ext16 (a : FullVal) : Option FullVal → Option FullVal
  | none => some (.cons a .nil)
  | some y => some (.cons a y)

def ext17 : FullVal → Option FullVal → Option FullVal
  | .i64 v, none => some (.int v.toInt)
  | _, _ => none

def ext18 : FullVal → Option FullVal → Option FullVal
  | .int v, none => if fixMin ≤ v ∧ v ≤ fixMax then some (.i64 (Int64.ofInt v)) else none
  | _, _ => none

def ext22 : FullVal → Option FullVal → Option FullVal
  | .f64 bits, none => some (.floatBits bits)
  | _, _ => none

def ext23 : FullVal → Option FullVal → Option FullVal
  | .floatBits bits, none => some (.f64 bits)
  | _, _ => none

def ext30 : FullVal → Option FullVal → Option FullVal
  | .bool x, none => some (FullVal.ofBool true x)
  | _, _ => none

/-- The value of an operation outside the mirror's codes (`none`: ill-typed or stuck). -/
def extEval (names : List String) (o : Nat) (a : FullVal) (b : Option FullVal) : Option FullVal :=
  if 100 ≤ o ∧ o < 200 then
    match b with
    | none => (typeTestVal (o - 100) a).map .bool
    | some _ => none
  else if 200 ≤ o ∧ o < 300 then
    match b, cmpOfCode (o - 200) with
    | some vb, some c => (c.result names a vb).map .bool
    | _, _ => none
  else
    match o with
    | 10 => ext10 a b
    | 11 => ext11 a b
    | 14 => ext14 a b
    | 15 => ext15 a b
    | 16 => ext16 a b
    | 17 => ext17 a b
    | 18 => ext18 a b
    | 22 => ext22 a b
    | 23 => ext23 a b
    | 30 => ext30 a b
    | 28673 => match b with
      | some vb => (TypeTest.check .functionArity [a, vb]).map .bool
      | none => none
    | _ => none

theorem extEval_10 (names : List String) (a : FullVal) (b : Option FullVal) :
    extEval names 10 a b = ext10 a b := rfl

theorem extEval_11 (names : List String) (a : FullVal) (b : Option FullVal) :
    extEval names 11 a b = ext11 a b := rfl

theorem extEval_14 (names : List String) (a : FullVal) (b : Option FullVal) :
    extEval names 14 a b = ext14 a b := rfl

theorem extEval_15 (names : List String) (a : FullVal) (b : Option FullVal) :
    extEval names 15 a b = ext15 a b := rfl

theorem extEval_16 (names : List String) (a : FullVal) (b : Option FullVal) :
    extEval names 16 a b = ext16 a b := rfl

theorem extEval_17 (names : List String) (a : FullVal) (b : Option FullVal) :
    extEval names 17 a b = ext17 a b := rfl

theorem extEval_18 (names : List String) (a : FullVal) (b : Option FullVal) :
    extEval names 18 a b = ext18 a b := rfl

theorem extEval_22 (names : List String) (a : FullVal) (b : Option FullVal) :
    extEval names 22 a b = ext22 a b := rfl

theorem extEval_23 (names : List String) (a : FullVal) (b : Option FullVal) :
    extEval names 23 a b = ext23 a b := rfl

theorem extEval_30 (names : List String) (a : FullVal) (b : Option FullVal) :
    extEval names 30 a b = ext30 a b := rfl

/-- Failure of an operation outside the mirror's codes: `UNBOX_I64` and `FLOAT_UNBOX` fail off
their domain; every other code is total where it has a value. -/
def extFails (names : List String) (o : Nat) (a : FullVal) (b : Option FullVal) : Option Bool :=
  match extEval names o a b with
  | some _ => some false
  | none => if (o = 18 ∨ o = 23) ∧ b = none then some true else none

/-- `evalOp` on the mirror's codes, `extEval` on the others. -/
def evalOpX (names : List String) (o : Nat) (a : FullVal) (b : Option FullVal) : Option FullVal :=
  match opRow o a b with
  | some _ => evalOp o a b
  | none => extEval names o a b

/-- `failsOp` on the mirror's codes, `extFails` on the others. -/
def failsOpX (names : List String) (o : Nat) (a : FullVal) (b : Option FullVal) : Option Bool :=
  match opRow o a b with
  | some _ => failsOp o a b
  | none => extFails names o a b

theorem evalOpX_of_opRow {names : List String} {o : Nat} {a : FullVal} {b : Option FullVal}
    {r : Prim × List FullVal} (h : opRow o a b = some r) : evalOpX names o a b = evalOp o a b := by
  simp [evalOpX, h]

theorem failsOpX_of_opRow {names : List String} {o : Nat} {a : FullVal} {b : Option FullVal}
    {r : Prim × List FullVal} (h : opRow o a b = some r) : failsOpX names o a b = failsOp o a b := by
  simp [failsOpX, h]


/-! ### Lanes (P1, 12-14: `TypedOps`)

The lane of a node is the SSA value type of what it denotes (`valNode`'s first component in
V2's word rule takes `laneOf`). `opSig o` lists the operand lanes of `Op o` / `Fails o` and the
result lane; `none` in an operand position accepts any lane (`MakeCons` and the `OP_LIST`
elements are not type-checked by `instr_sym`). -/

/-- Operand lanes and result lane of an operation code. -/
def opSig (o : Nat) : Option (List (Option BeamcCore.Opt.ssa.ValType) × BeamcCore.Opt.ssa.ValType) :=
  let T := some BeamcCore.Opt.ssa.ValType.Term
  let I := some BeamcCore.Opt.ssa.ValType.I64
  if 100 ≤ o ∧ o < 200 then some ([T], .Bool)
  else if 200 ≤ o ∧ o < 300 then some ([T, T], .Bool)
  else match o with
  | 1 | 2 | 13 => some ([T, T], .Term)
  | 3 | 4 | 12 | 19 | 20 | 21 => some ([I, I], .I64)
  | 5 | 6 => some ([I, I], .Bool)
  | 7 => some ([T, T], .Term)
  | 8 | 9 => some ([T], .Term)
  | 10 | 11 => some ([T, T], .Bool)
  | 14 => some ([T, T], .Term)
  | 15 => some ([T, T], .Term)
  | 16 => some ([T, T], .Term)
  | 17 => some ([I], .Term)
  | 18 => some ([T], .I64)
  | 22 => some ([some .F64], .Term)
  | 23 => some ([T], .F64)
  | 30 => some ([some .Bool], .Term)
  | 28673 => some ([T, T], .Bool)
  | _ => none

/-- The lane of arena node `i` (`none`: a node without a value lane). -/
def laneOf (f : BeamcCore.Opt.ssa.SsaFunction) (ar : Arena) (i : Nat) : Option BeamcCore.Opt.ssa.ValType :=
  match ar[i]? with
  | some (.val v) => f.val_types.val[v]?
  | some (.int _) | some (.atomC _) | some .nilC | some (.floatC _) | some (.litC _) => some .Term
  | some (.i64C _) => some .I64
  | some (.boolC _) => some .Bool
  | some (.f64C _) => some .F64
  | some (.op o _ _) => (opSig o).map (·.2)
  | _ => none

/-- An operand of lane `actual` fits the expected lane (`none`: any). -/
def LaneFits (expected actual : Option BeamcCore.Opt.ssa.ValType) : Prop :=
  match expected with
  | none => True
  | some t => actual.map valTypeCode = some (valTypeCode t)

/-- **`TypedOps`**: every `Op` / `Fails` node's operands have the lanes of its code. A unary
code has `NONE` as its second operand. -/
def TypedOps (f : BeamcCore.Opt.ssa.SsaFunction) (ar : Arena) : Prop :=
  ∀ (j o a b : Nat), (ar[j]? = some (Node.op o a b) ∨ ar[j]? = some (Node.fails o a b)) →
    ∃ ins out, opSig o = some (ins, out) ∧
      match ins with
      | [x] => LaneFits x (laneOf f ar a) ∧ b = NONE
      | [x, y] => LaneFits x (laneOf f ar a) ∧ (b = NONE ∨ LaneFits y (laneOf f ar b))
      | _ => False

/-- `⟦i⟧`: the value arena node `i` denotes. -/
def denote (ar : Arena) (E : Env) (i : Nat) : Option FullVal :=
  match ar[i]? with
  | some (.val v) => E.val v
  | some (.int n) => some (.int n)
  | some (.i64C n) => some (.i64 (Int64.ofInt n))
  | some (.boolC b) => some (.bool b)
  | some (.atomC a) => some (.atom a)
  | some .nilC => some .nil
  | some (.floatC bits) => some (.floatBits (UInt64.ofNat bits))
  | some (.f64C bits) => some (.f64 (UInt64.ofNat bits))
  | some (.litC n) => E.literal n
  | some (.fresh k) => E.fresh k
  | some (.op o a b) =>
    if a < i then
      match denote ar E a with
      | none => none
      | some va =>
        if b = NONE then evalOpX E.names o va none
        else if b < i then
          match denote ar E b with
          | none => none
          | some vb => evalOpX E.names o va (some vb)
        else none
    else none
  | some (.fails ..) | some (.word _) | none => none
termination_by i

/-- `⟦i⟧` for a failure node `Fails(o, a, b)`. -/
def denoteFails (ar : Arena) (E : Env) (i : Nat) : Option Bool :=
  match ar[i]? with
  | some (.fails o a b) =>
    if a < i then
      match denote ar E a with
      | none => none
      | some va =>
        if b = NONE then failsOpX E.names o va none
        else if b < i then
          match denote ar E b with
          | none => none
          | some vb => failsOpX E.names o va (some vb)
        else none
    else none
  | _ => none

/-- The exception the `Fails` node `i` raises, as `failExc` (`badarith` where `denoteFails`
is not `some true`). -/
def denoteFailExc (ar : Arena) (E : Env) (i : Nat) : Exception :=
  match ar[i]? with
  | some (.fails o a b) =>
    if a < i then
      match denote ar E a with
      | none => badarithExc
      | some va =>
        if b = NONE then failExc o va none
        else if b < i then
          match denote ar E b with
          | none => badarithExc
          | some vb => failExc o va (some vb)
        else badarithExc
    else badarithExc
  | _ => badarithExc

/-- The values of a list of symbols, all defined. -/
def denoteAll (ar : Arena) (E : Env) (syms : List Nat) : Option (List FullVal) :=
  syms.mapM (denote ar E)

/-- The shape lane of a value (B3, 12-14: SSOT for `WordRule`'s lane): raw `.bool` / `.i64` /
`.f64` are their lanes, every other value is a term. -/
def valLane : FullVal → BeamcCore.Opt.ssa.ValType
  | .bool _ => .Bool
  | .i64 _ => .I64
  | .f64 _ => .F64
  | _ => .Term

/-- A value fits lane `t`: its shape lane is `t`, and a `Term`-lane value has the term shape at
every depth (`FullVal.TermShape`). -/
def LaneValue (t : BeamcCore.Opt.ssa.ValType) (x : FullVal) : Prop :=
  valLane x = t ∧ (t = .Term → FullVal.TermShape x)

/-- **`EnvTyped`**: the environment gives every SSA value a value of its declared lane, and every
literal is a term. The walk supplies it from the register typing (K2's `RegsTyped`). -/
def EnvTyped (f : BeamcCore.Opt.ssa.SsaFunction) (E : Env) : Prop :=
  (∀ (v : Nat) t x, f.val_types.val[v]? = some t → E.val v = some x → LaneValue t x) ∧
  (∀ n x, E.literal n = some x → FullVal.TermShape x)

theorem termShape_valLane {x : FullVal} (h : FullVal.TermShape x) : valLane x = .Term := by
  cases h <;> rfl

theorem laneValue_term {x : FullVal} (h : FullVal.TermShape x) : LaneValue .Term x :=
  ⟨termShape_valLane h, fun _ => h⟩

theorem laneValue_bool (b : Bool) : LaneValue .Bool (.bool b) := ⟨rfl, fun h => by cases h⟩

theorem laneValue_i64 (x : Int64) : LaneValue .I64 (.i64 x) := ⟨rfl, fun h => by cases h⟩

theorem laneValue_f64 (x : UInt64) : LaneValue .F64 (.f64 x) := ⟨rfl, fun h => by cases h⟩

theorem LaneValue.term {x : FullVal} (h : LaneValue .Term x) : FullVal.TermShape x := h.2 rfl

theorem laneFits_some {t : BeamcCore.Opt.ssa.ValType} {a : Option BeamcCore.Opt.ssa.ValType}
    (h : LaneFits (some t) a) : a = some t := by
  unfold LaneFits at h
  cases a with
  | none => simp at h
  | some a' => cases a' <;> cases t <;> simp_all [valTypeCode]

theorem listVals_termShape : ∀ {l : FullVal} {xs : List FullVal}, FullVal.TermShape l →
    listVals l = some xs → ∀ x ∈ xs, FullVal.TermShape x
  | .nil, xs, _, h => by simp [listVals] at h; subst h; simp
  | .cons hd tl, xs, sh, h => by
    rw [FullVal.TermShape.cons_iff] at sh
    simp only [listVals] at h
    cases ht : listVals tl with
    | none => simp [ht] at h
    | some ys =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact sh.1
      · exact listVals_termShape sh.2 ht x hx

theorem opRow_none_of_ge {o : Nat} (h : 22 ≤ o) (a : FullVal) (b : Option FullVal) :
    opRow o a b = none := by
  unfold opRow
  split <;> first | omega | rfl

theorem opSig_range {o : Nat} {p : List (Option BeamcCore.Opt.ssa.ValType) × BeamcCore.Opt.ssa.ValType}
    (h : opSig o = some p) : (100 ≤ o ∧ o < 200) ∨ (200 ≤ o ∧ o < 300) ∨ o ≤ 30 ∨ o = 28673 := by
  unfold opSig at h
  split_ifs at h with h1 h2
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · right; right
    split at h <;> first | (left; omega) | (right; rfl) | simp at h

theorem valLane_i64 {x : FullVal} (h : valLane x = .I64) : ∃ y, x = .i64 y := by
  cases x <;> simp_all [valLane]

theorem valLane_f64 {x : FullVal} (h : valLane x = .F64) : ∃ y, x = .f64 y := by
  cases x <;> simp_all [valLane]

theorem valLane_bool {x : FullVal} (h : valLane x = .Bool) : ∃ y, x = .bool y := by
  cases x <;> simp_all [valLane]

theorem arith_shape {op : FloatOp} {f : Int → Int → Int} {a b v : FullVal}
    (h : pureArith op f [a, b] = .values [v]) : FullVal.TermShape v := by
  simp only [pureArith] at h
  cases hm : mixedArithmetic op f a b with
  | none => simp [hm, pureArithOutcome] at h
  | some x =>
    have hx : FullVal.TermShape x := by
      unfold mixedArithmetic at hm
      split at hm
      · cases hm; exact .int _
      · obtain ⟨⟨bits, rfl⟩, -⟩ := mixedFloat_some hm; exact .floatBits _
    rw [hm] at h
    cases x
    case int r =>
      simp only [pureArithOutcome] at h
      split at h
      · simp only [PureOutcome.values.injEq, List.cons.injEq, and_true] at h
        subst h; exact .int r
      · simp at h
    all_goals
      simp only [pureArithOutcome, PureOutcome.values.injEq, List.cons.injEq, and_true] at h
      subst h; exact hx

/-- The value of a typed operation has the lane of its code. -/
theorem evalOpX_lane {names : List String} {o : Nat} {va : FullVal} {vb : Option FullVal}
    {ins : List (Option BeamcCore.Opt.ssa.ValType)} {out : BeamcCore.Opt.ssa.ValType} {v : FullVal}
    (sig : opSig o = some (ins, out))
    (la : ∀ t, ins.head? = some (some t) → LaneValue t va)
    (lb : ∀ t w, ins[1]? = some (some t) → vb = some w → LaneValue t w)
    (h : evalOpX names o va vb = some v) : LaneValue out v := by
  rcases opSig_range sig with r | r | r | r
  · have ge : 22 ≤ o := by omega
    simp only [opSig, r, and_self, if_true, Option.some.injEq, Prod.mk.injEq] at sig
    obtain ⟨-, rfl⟩ := sig
    simp only [evalOpX, opRow_none_of_ge ge] at h
    unfold extEval at h
    simp only [r, and_self, if_true] at h
    cases vb with
    | none =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨b, -, rfl⟩ := h
      exact laneValue_bool b
    | some _ => simp at h
  · have ge : 22 ≤ o := by omega
    have n1 : ¬ (100 ≤ o ∧ o < 200) := by omega
    simp only [opSig, r, n1, and_self, if_true, if_false, Option.some.injEq, Prod.mk.injEq] at sig
    obtain ⟨-, rfl⟩ := sig
    simp only [evalOpX, opRow_none_of_ge ge] at h
    unfold extEval at h
    simp only [r, n1, and_self, if_true, if_false] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨b, -, rfl⟩ := h
      exact laneValue_bool b
    · simp at h
  · match o, r, sig, h with
    -- Term arithmetic: `add` / `sub` / `mul`
    | 1, _, sig, h | 2, _, sig, h | 13, _, sig, h =>
      simp [opSig] at sig
      obtain ⟨rfl, rfl⟩ := sig
      simp only [List.head?_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, forall_eq'] at la lb
      cases vb with
      | none => simp [evalOpX, opRow, extEval, ext10, ext11, ext14, ext15, ext16, ext17, ext18, ext22, ext23, ext30] at h
      | some w =>
        simp only [evalOpX, opRow, evalOp, pureEval] at h
        split at h
        · rename_i hv; cases h; exact laneValue_term (arith_shape hv)
        · simp at h
    -- I64 arithmetic and comparisons
    | 3, _, sig, h | 4, _, sig, h | 12, _, sig, h | 19, _, sig, h | 20, _, sig, h | 21, _, sig, h | 5, _, sig, h | 6, _, sig, h =>
      simp [opSig] at sig
      obtain ⟨rfl, rfl⟩ := sig
      simp only [List.head?_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, forall_eq'] at la lb
      obtain ⟨x, rfl⟩ := valLane_i64 la.1
      cases vb with
      | none => simp [evalOpX, opRow, extEval, ext10, ext11, ext14, ext15, ext16, ext17, ext18, ext22, ext23, ext30] at h
      | some w =>
        obtain ⟨y, rfl⟩ := valLane_i64 (lb .I64 w rfl rfl).1
        simp only [evalOpX, opRow, evalOp] at h
        split at h
        · rename_i v' heq
          simp only [Option.some.injEq] at h
          subst h
          simp only [pureEval] at heq
          (try split at heq) <;> simp at heq <;> subst heq <;>
            first | exact laneValue_i64 _ | exact laneValue_bool _
        · simp at h
    -- `tupleGet`
    | 7, _, sig, h =>
      simp [opSig] at sig
      obtain ⟨rfl, rfl⟩ := sig
      simp only [List.head?_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, forall_eq'] at la lb
      have ta := la.term
      cases vb with
      | none => simp [evalOpX, opRow, extEval, ext10, ext11, ext14, ext15, ext16, ext17, ext18, ext22, ext23, ext30] at h
      | some w =>
        obtain ⟨i, rfl⟩ : ∃ i, w = .int i := by
          cases w <;> first | exact ⟨_, rfl⟩ | simp [evalOpX, opRow, extEval] at h
        · by_cases hi : 0 ≤ i
          · have e : evalOpX names 7 va (some (.int i)) =
                (match pureEval (.tupleGet i.toNat) [va] with
                  | .values [v] => some v
                  | _ => none) := by
              simp [evalOpX, evalOp, opRow, hi]
            rw [e] at h
            obtain ⟨fs, rfl⟩ : ∃ fs, va = .tuple fs := by
              cases va <;> first | exact ⟨_, rfl⟩ | simp [pureEval] at h
            simp only [pureEval] at h
            cases he : fs[i.toNat]? with
            | none => simp [he] at h
            | some e =>
              simp only [he, Option.some.injEq] at h
              subst h
              exact laneValue_term ((FullVal.TermShape.tuple_iff.mp ta) e (List.mem_of_getElem? he))
          · have e : evalOpX names 7 va (some (.int i)) = none := by
              simp [evalOpX, opRow, hi, extEval]
            rw [e] at h
            simp at h
    -- `consHead` / `consTail`
    | 8, _, sig, h | 9, _, sig, h =>
      simp [opSig] at sig
      obtain ⟨rfl, rfl⟩ := sig
      simp only [List.head?_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, forall_eq'] at la lb
      have ta := la.term
      cases vb with
      | some w => simp [evalOpX, opRow, extEval, ext10, ext11, ext14, ext15, ext16, ext17, ext18, ext22, ext23, ext30] at h
      | none =>
        simp only [evalOpX, opRow, evalOp, pureEval] at h
        cases va
        case cons hd tl =>
          simp at h; subst h
          have := FullVal.TermShape.cons_iff.mp ta
          first | exact laneValue_term this.1 | exact laneValue_term this.2
        all_goals simp at h
    -- `TestArity` / `IsTaggedTuple`
    | 10, _, sig, h | 11, _, sig, h =>
      simp [opSig] at sig
      obtain ⟨rfl, rfl⟩ := sig
      simp only [List.head?_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, forall_eq'] at la lb
      simp only [evalOpX, opRow, extEval_10, extEval_11, extEval_14, extEval_15, extEval_16, extEval_17, extEval_18, extEval_22, extEval_23, extEval_30, ext10, ext11, ext14, ext15, ext16, ext17, ext18, ext22, ext23, ext30] at h
      repeat' split at h
      all_goals first
        | (simp only [Option.map_eq_some_iff] at h; obtain ⟨b, -, rfl⟩ := h; exact laneValue_bool b)
        | (simp at h; done)
        | (simp at h; subst_vars; exact laneValue_bool _)
    -- `MakeTuple`
    | 14, _, sig, h =>
      simp [opSig] at sig
      obtain ⟨rfl, rfl⟩ := sig
      simp only [List.head?_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, forall_eq'] at la lb
      have ta := la.term
      simp only [evalOpX, opRow, extEval_10, extEval_11, extEval_14, extEval_15, extEval_16, extEval_17, extEval_18, extEval_22, extEval_23, extEval_30, ext10, ext11, ext14, ext15, ext16, ext17, ext18, ext22, ext23, ext30] at h
      cases va
      case int n =>
        cases vb with
        | none =>
          simp only at h
          split at h
          · simp at h; subst h; exact laneValue_term (.tuple (by simp))
          · simp at h
        | some l =>
          have tl := (lb .Term l rfl rfl).term
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨xs, hxs, h⟩ := h
          split at h
          · simp at h; subst h
            exact laneValue_term (.tuple (listVals_termShape tl hxs))
          · simp at h
      all_goals (cases vb <;> simp at h)
    -- `MakeCons` / `OP_LIST`
    | 15, _, sig, h | 16, _, sig, h =>
      simp [opSig] at sig
      obtain ⟨rfl, rfl⟩ := sig
      simp only [List.head?_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, forall_eq'] at la lb
      have ta := la.term
      simp only [evalOpX, opRow, extEval_10, extEval_11, extEval_14, extEval_15, extEval_16, extEval_17, extEval_18, extEval_22, extEval_23, extEval_30, ext10, ext11, ext14, ext15, ext16, ext17, ext18, ext22, ext23, ext30] at h
      cases vb with
      | none =>
        simp at h <;> subst h <;> exact laneValue_term (.cons ta .nil)
      | some w =>
        have tw := (lb .Term w rfl rfl).term
        simp at h <;> subst h <;> exact laneValue_term (.cons ta tw)
    -- boxing
    | 17, _, sig, h | 18, _, sig, h | 22, _, sig, h | 23, _, sig, h | 30, _, sig, h =>
      simp [opSig] at sig
      obtain ⟨rfl, rfl⟩ := sig
      simp only [List.head?_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, forall_eq'] at la lb
      simp only [evalOpX, opRow, extEval_10, extEval_11, extEval_14, extEval_15, extEval_16, extEval_17, extEval_18, extEval_22, extEval_23, extEval_30, ext10, ext11, ext14, ext15, ext16, ext17, ext18, ext22, ext23, ext30] at h
      repeat' split at h
      all_goals first
        | (simp at h; done)
        | (simp at h; subst_vars; first
            | exact laneValue_term (.int _) | exact laneValue_i64 _ | exact laneValue_f64 _
            | exact laneValue_term (.floatBits _)
            | exact laneValue_term (.atom _)
            | (simp only [FullVal.ofBool]; exact laneValue_term (.atom _)))
    | n + 31, r, _, _ => omega
    | 0, _, sig, _ | 24, _, sig, _ | 25, _, sig, _ | 26, _, sig, _ | 27, _, sig, _
    | 28, _, sig, _ | 29, _, sig, _ => simp [opSig] at sig
  · subst r
    have n1 : ¬(100 ≤ 28673 ∧ 28673 < 200) := by omega
    have n2 : ¬(200 ≤ 28673 ∧ 28673 < 300) := by omega
    simp only [evalOpX, opRow_none_of_ge (by omega : 22 ≤ 28673), extEval, n1, n2, ite_false] at h
    cases vb with
    | none => simp at h
    | some w =>
      cases hchk : TypeTest.functionArity.check [va, w] with
      | none => simp [hchk] at h
      | some b =>
        simp only [hchk, Option.map_some, Option.some.injEq] at h
        subst h
        simp only [opSig, Option.some.injEq, Prod.mk.injEq] at sig
        obtain ⟨-, rfl⟩ := sig
        exact laneValue_bool b

/-- **`denoteTyped`** (B3's `ValSem` field), strengthened: under a typed environment, a node of
lane `t` denotes a value of lane `t`, a term at every depth when `t` is `Term`. -/
theorem denote_laneValue {f : BeamcCore.Opt.ssa.SsaFunction} {ar : Arena} {E : Env}
    (env : EnvTyped f E) (typed : TypedOps f ar) :
    ∀ i t v, laneOf f ar i = some t → denote ar E i = some v → LaneValue t v := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro t v hl hd
  unfold laneOf at hl
  rw [denote.eq_def] at hd
  cases hn : ar[i]? with
  | none => simp [hn] at hl
  | some n =>
    rw [hn] at hl hd
    cases n
    all_goals dsimp only at hl hd
    case val x => exact env.1 x t v hl hd
    case int n =>
      simp only [Option.some.injEq] at hl hd; subst hl hd; exact laneValue_term (.int n)
    case atomC a =>
      simp only [Option.some.injEq] at hl hd; subst hl hd; exact laneValue_term (.atom a)
    case nilC =>
      simp only [Option.some.injEq] at hl hd; subst hl hd; exact laneValue_term .nil
    case floatC b =>
      simp only [Option.some.injEq] at hl hd; subst hl hd; exact laneValue_term (.floatBits _)
    case litC n =>
      simp only [Option.some.injEq] at hl; subst hl; exact laneValue_term (env.2 n v hd)
    case i64C n =>
      simp only [Option.some.injEq] at hl hd; subst hl hd; exact laneValue_i64 _
    case boolC b =>
      simp only [Option.some.injEq] at hl hd; subst hl hd; exact laneValue_bool b
    case f64C b =>
      simp only [Option.some.injEq] at hl hd; subst hl hd; exact laneValue_f64 _
    case op o a b =>
      obtain ⟨ins, out, sig, shape⟩ := typed i o a b (Or.inl hn)
      simp only [sig, Option.map_some, Option.some.injEq] at hl
      subst hl
      by_cases ha : a < i
      swap
      · simp [ha] at hd
      simp only [ha, if_true] at hd
      cases hda : denote ar E a with
      | none => simp [hda] at hd
      | some va =>
        simp only [hda] at hd
        have la : ∀ t, ins.head? = some (some t) → LaneValue t va := by
          intro t ht
          match ins, shape with
          | [x], ⟨fx, _⟩ =>
            simp at ht; subst ht
            exact ih a ha t va (laneFits_some fx) hda
          | [x, y], ⟨fx, _⟩ =>
            simp at ht; subst ht
            exact ih a ha t va (laneFits_some fx) hda
          | [], h => exact h.elim
          | _ :: _ :: _ :: _, h => exact h.elim
        by_cases hb : b = NONE
        · simp only [hb, if_true] at hd
          exact evalOpX_lane sig la (fun _ _ _ h => by cases h) hd
        · simp only [hb, if_false] at hd
          by_cases hb' : b < i
          swap
          · simp [hb'] at hd
          simp only [hb', if_true] at hd
          cases hdb : denote ar E b with
          | none => simp [hdb] at hd
          | some vb =>
            simp only [hdb] at hd
            refine evalOpX_lane sig la ?_ hd
            intro t w ht hw
            simp only [Option.some.injEq] at hw
            subst hw
            match ins, shape with
            | [x], ⟨_, bn⟩ => exact absurd bn hb
            | [x, y], ⟨_, fy⟩ =>
              simp at ht; subst ht
              rcases fy with bn | fy
              · exact absurd bn hb
              · exact ih b hb' t vb (laneFits_some fy) hdb
            | [], h => exact h.elim
            | _ :: _ :: _ :: _, h => exact h.elim
    all_goals simp at hl

/-- **`denoteTyped`** (B3's `ValSem` field): under a typed environment, a node of lane `t`
denotes a value of shape lane `t`. -/
theorem denoteTyped_of_envTyped {f : BeamcCore.Opt.ssa.SsaFunction} {ar : Arena} {E : Env}
    (env : EnvTyped f E) (typed : TypedOps f ar) (wf : ar.WF) :
    ∀ i t v, laneOf f ar i = some t → denote ar E i = some v → valLane v = t :=
  fun i t v hl hd => (denote_laneValue env typed i t v hl hd).1


end BeamcProofs.SsaSym
