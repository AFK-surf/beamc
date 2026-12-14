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
    match o, a, b with
    | 10, .tuple fs, some (.int n) => if 0 ≤ n then some (.bool (fs.length == n.toNat)) else none
    | 11, v, some (.int w) =>
      (TypeTest.check (.taggedTuple (unpackTag w).1 (unpackTag w).2) [v]).map .bool
    | 14, .int n, none => if n = 0 then some (.tuple []) else none
    | 14, .int n, some l =>
      (listVals l).bind fun xs => if (xs.length : Int) = n then some (.tuple xs) else none
    | 15, x, some y => some (.cons x y)
    | 16, x, none => some (.cons x .nil)
    | 16, x, some y => some (.cons x y)
    | 17, .i64 v, none => some (.int v.toInt)
    | 18, .int v, none => if fixMin ≤ v ∧ v ≤ fixMax then some (.i64 (Int64.ofInt v)) else none
    | 22, .f64 bits, none => some (.floatBits bits)
    | 23, .floatBits bits, none => some (.f64 bits)
    | 30, .bool x, none => some (FullVal.ofBool true x)
    | _, _, _ => none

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
  | 15 => some ([none, none], .Term)
  | 16 => some ([none, T], .Term)
  | 17 => some ([I], .Term)
  | 18 => some ([T], .I64)
  | 22 => some ([some .F64], .Term)
  | 23 => some ([T], .F64)
  | 30 => some ([some .Bool], .Term)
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

/-- **`denoteTyped`** (B3's `ValSem` field): under a typed environment, a node of lane `t`
denotes a value of shape lane `t`. (Proof with rule 8's Draft.) -/
theorem denoteTyped_of_envTyped {f : BeamcCore.Opt.ssa.SsaFunction} {ar : Arena} {E : Env}
    (env : EnvTyped f E) (typed : TypedOps f ar) (wf : ar.WF) :
    ∀ i t v, laneOf f ar i = some t → denote ar E i = some v → valLane v = t := by
  sorry


end BeamcProofs.SsaSym
