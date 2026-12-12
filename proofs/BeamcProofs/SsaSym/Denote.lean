import BeamcProofs.SsaSym.Mirror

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

/-- `Prim.eval` on the value-numberable primitives (`Prim.valueNumberable`) and the
representation changes `boxI64` / `floatBox` / `floatUnbox` (process-free in `Prim.eval` too;
`OP_BOX_I64` / `OP_FLOAT_*` nodes of cut certificates), without the process. Every other
primitive is `malformed` here. -/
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
  | .boxI64, [.i64 value] => .values [.int value.toInt]
  | .floatBox, [.f64 bits] => .values [.floatBits bits]
  | .floatUnbox, [.floatBits bits] => .values [.f64 bits]
  | .floatUnbox, [_] => .failed ⟨.error, .atom atomBadarg, .nil⟩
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
  | 17, none => some (.boxI64, [a])
  | 18, none => some (.unboxI64, [a])
  | 19, some b => some (.wrapI64 .add, [a, b])
  | 20, some b => some (.wrapI64 .sub, [a, b])
  | 21, some b => some (.wrapI64 .mul, [a, b])
  | 22, none => some (.floatBox, [a])
  | 23, none => some (.floatUnbox, [a])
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
example : OP_BOX_I64 = 17 := rfl
example : OP_UNBOX_I64 = 18 := rfl
example : OP_FLOAT_BOX = 22 := rfl
example : OP_FLOAT_UNBOX = 23 := rfl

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
        if b = NONE then evalOp o va none
        else if b < i then
          match denote ar E b with
          | none => none
          | some vb => evalOp o va (some vb)
        else none
    else none
  | some (.fails ..) | some .word | none => none
termination_by i

/-- `⟦i⟧` for a failure node `Fails(o, a, b)`. -/
def denoteFails (ar : Arena) (E : Env) (i : Nat) : Option Bool :=
  match ar[i]? with
  | some (.fails o a b) =>
    if a < i then
      match denote ar E a with
      | none => none
      | some va =>
        if b = NONE then failsOp o va none
        else if b < i then
          match denote ar E b with
          | none => none
          | some vb => failsOp o va (some vb)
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

end BeamcProofs.SsaSym
