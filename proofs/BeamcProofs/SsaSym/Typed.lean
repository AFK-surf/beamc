import BeamcProofs.Opt.Extracted.CoreToFullSsa
/-!
# Register typing

One definition of "the registers hold values of their SSA types", shared by every consumer:

* `ReprOf t x` — the representation a value of SSA type `t` has in the reference machine;
* `RegsTyped f entry regs` — every SSA value of `f` that has a value in `regs` (read through
  `CoreToFullSsa.operand`) has the representation of its `val_types` type.

**The scope is every slot, not "in scope".** `CoreToFullSsa.slot` is injective. Each slot is
written only for its own SSA value: a row's destinations, an edge's block parameters, a call's
results. Slots never written read `none`, given that the initial registers hold exactly the
entry arguments. So the invariant needs no dominance argument.

The typing facts come from `opt/wf.rs`, stated here in spec form:

* `RowTyped sigs f ins` — `wf`'s row rule (`Ctx::instr`, `wf.rs:217-433`);
* `TermTyped sigs f t` — its terminator rule (`Ctx::term`, `wf.rs:437-480`);
* `WfTyped sigs f` — the entry parameters have the parameter types, and every row and
  terminator passes.

The operand clauses are collected as `wf` states them. `sigs` holds the callee signatures that
the call rules consult. It comes from the program (`sigsOf`), and an intra-function pass leaves
it unchanged.

**Pending row rules.** Since M1b every `PrimOp` has its result rule in `wf` (`prim_results`,
`primRule`), and `prim_eval_typed` (`Opt/FullPassSound/TypedNumeric.lean`) proves the reference
results of the lowered rows typed. Three rows read a value out of a term (`PrimPending`:
`MapGetElements`, `GetRecordElements`, `BuildStacktrace`); for them the core theorem takes
`PrimPendingSound` as a named premise until the stored values are typed.

**What uses it.**
* The core theorem: `WfTyped` + `verify_code` + `PrimPendingSound` ⇒ `RegsTyped` at every
  reachable reference state (`Opt/FullPassSound/TypedRegs.lean`: `typed_history`, and
  `typed_reachable_f0` for the F0 rows; `Opt/FullPassSound/TypedNumeric.lean`:
  `typed_reachable_f1a` for the numeric rows). Across calls, on every frame:
  `Opt/FullPassSound/TypedCalls.lean`, `typed_reachable_f1` (for V2's `MachRel`).
* P1's `settled_of_typed` (`SsaSym/Commute.lean`, `Settled`).
* LV's `SettledSym`.
* Route B's `TypedEnv` (`RouteB/NormFact.lean`, `typedEnv_of_regsTyped`).
-/

namespace BeamcProofs.SsaSym

open Spec FullMachine FullSsa
open BeamcCore.Opt

/-- The representation a value of SSA type `t` has in the reference machine.

* `I64` / `F64` / `Bool`: the raw register (`.i64` / `.f64` / `.bool`).
* `Term`: anything but a raw number (`.i64` / `.f64`). Since S-BOOLREP the reference lowering
  boxes every Boolean result written to a `Term` destination (`CoreToFullSsa.boxedFor`,
  `ExtPrim.boxBool`), so a `Term` register never receives a raw `.bool`. Tightening this clause
  to `FullVal.TermShape` (no raw `.i64` / `.f64` / `.bool` at any depth) is a per-row obligation
  of the `RegsTyped` reachability theorem; the shape lemmas are `Prim.isFloat_boxed_shape`,
  `ExtPrim.test_boxed_shape` and `ExtPrim.boxBool_shape`.
* `RawHeapPtr`: unconstrained. `wf` does not forbid the type (only comparing it,
  `wf.rs:261`), and no consumer reads its representation. -/
def ReprOf : ssa.ValType → FullVal → Prop
  | .Term, .i64 _ | .Term, .f64 _ => False
  | .Term, _ => True
  | .I64, .i64 _ => True
  | .F64, .f64 _ => True
  | .Bool, .bool _ => True
  | .RawHeapPtr, _ => True
  | _, _ => False

/-- `v` has type `t` in `f`. -/
def TyIs (f : ssa.SsaFunction) (v : ssa.ValId) (t : ssa.ValType) : Prop :=
  f.val_types.val[v.val]? = some t

/-- A value has the representation of its SSA type. -/
def TypedVal (f : ssa.SsaFunction) (id : ssa.ValId) (x : FullVal) : Prop :=
  ∃ t, TyIs f id t ∧ ReprOf t x

/-- Every SSA value of `f` that has a value in `regs` has the representation of its type. -/
def RegsTyped (f : ssa.SsaFunction) (entry : List ssa.ValId) (regs : RegFile) : Prop :=
  ∀ id x, (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry id).read regs = some x →
    TypedVal f id x

/-- Callee signatures the call rules consult. -/
structure Sigs where
  params : ssa.FuncId → Option (List ssa.ValType)
  rets : ssa.FuncId → Option (List ssa.ValType)

/-- The signatures of a program's functions. -/
def sigsOf (p : ssa.SsaProgram) : Sigs where
  params c := (p.functions.val[c.val]?).map (·.param_types.val)
  rets c := (p.functions.val[c.val]?).map (·.ret_types.val)

/-- `wf`'s `int_like`. -/
def IntLike (t : ssa.ValType) : Prop := t = .Term ∨ t = .I64

/-- Every value of `vs` has type `t` (`wf`'s `want_all`). -/
def AllTy (f : ssa.SsaFunction) (vs : List ssa.ValId) (t : ssa.ValType) : Prop :=
  ∀ v ∈ vs, TyIs f v t

/-- Result types of a `Prim` row that the row rule fixes, one per destination (`wf` rejects
other arities). `none`: the result rule is `primRule`. -/
def primResultTypes : ssa.PrimOp → Option (List ssa.ValType)
  | .IntBitOp _ => some [.I64]
  | .Bif .TupleSize .. | .Bif .ByteSize .. | .Bif .BitSize .. | .Bif .MathSqrt .. => some [.Term]
  | .Bif .Band .. | .Bif .Bor .. | .Bif .Bxor .. | .Bif .Bnot .. | .Bif .Bsl .. | .Bif .Bsr .. =>
    some [.Term]
  | _ => none

/-- Operand types of a `Prim` row the row rule fixes: `IntBitOp` operands are `I64`
(`wf.rs:424`), bitwise-BIF operands are `Term` (`wf.rs:383`), float conversions take one `Term`,
and float arithmetic takes one (`Neg`/`Sqrt`) or two (`Add`/`Sub`/`Mul`/`Div`) `F64` operands. -/
def PrimArgsTyped (f : ssa.SsaFunction) (op : ssa.PrimOp) (args : List ssa.ValId) : Prop :=
  match op with
  | .IntBitOp _ => AllTy f args .I64
  | .Bif .Band .. | .Bif .Bor .. | .Bif .Bxor .. | .Bif .Bnot .. | .Bif .Bsl .. | .Bif .Bsr .. =>
    AllTy f args .Term
  | .FloatFromTerm | .FloatUnbox => args.length = 1 ∧ AllTy f args .Term
  | .FloatArith .Neg | .FloatArith .Sqrt
  | .FloatArithUnchecked .Neg | .FloatArithUnchecked .Sqrt =>
    args.length = 1 ∧ AllTy f args .F64
  | .FloatArith _ | .FloatArithUnchecked _ =>
    args.length = 2 ∧ AllTy f args .F64
  | _ => True

/-- The result rule `wf`'s `prim_results` gives an operation (`wf.rs`, M1b): no result or one
truth value, `n` terms, one value of a type, one term per looked-up key, or the `NifStart` form. -/
inductive ResultRule where
  | guard
  | terms (n : Nat)
  | one (t : ssa.ValType)
  | mapGet
  | nifStart

/-- `prim_results`, arm by arm. -/
def primRule : ssa.PrimOp → ResultRule
  | .TypeTest _ | .IsFunctionArity | .TestArity _ | .IsTaggedTuple .. | .IsNativeRecord _
  | .IsRecordAccessible _ | .Cmp _ | .HasMapFields | .FloatCmp _ | .BsTestTail _ | .BsTestUnit _
  | .BsEnsureAtLeast .. | .BsEnsureExactly _ | .BsMatchString .. | .BsEqual .. => .guard
  | .TupleSetElement _ | .UpdateRecord .. | .MapPutAssoc | .MapPutExact | .PutRecord ..
  | .GetRecordField .. | .CatchValue | .BuildStacktrace | .RawRaise | .FloatBox | .FloatTrunc ..
  | .Bif .. | .RecvMarkerReserve | .BsStartMatch | .BsGetPosition | .BsGetTail | .BsGet ..
  | .BsInitWritable | .BsCreateBin .. => .terms 1
  | .MapGetElements => .mapGet
  | .GetRecordElements keys => .terms keys.val.length
  | .GetException => .terms 3
  | .FloatFromTerm | .FloatUnbox | .FloatArith _ | .FloatArithUnchecked _ => .one .F64
  | .IntBitOp _ => .one .I64
  | .ReRaise | .Raise _ | .CheckTimeout | .RecvNext | .RecvTimeout | .RecvMarkerBind
  | .RecvMarkerUse | .RecvMarkerClear | .BsSetPosition | .BsSkip .. => .terms 0
  | .NifStart => .nifStart

/-- Destinations `dsts` of a row with operands `args` follow the rule. (`mapGet` also fixes the
count, `args.length - 1`, which the typing does not need.) -/
def ResultRule.Typed (f : ssa.SsaFunction) (args : List ssa.ValId) : ResultRule → List ssa.ValId → Prop
  | .guard, ds => ds = [] ∨ ∃ d, ds = [d] ∧ (TyIs f d .Bool ∨ TyIs f d .Term)
  | .terms n, ds => ds.length = n ∧ AllTy f ds .Term
  | .one t, ds => ∃ d, ds = [d] ∧ TyIs f d t
  | .mapGet, ds => args ≠ [] ∧ AllTy f ds .Term
  | .nifStart, ds => if args = [] then ds = [] else ∃ d, ds = [d] ∧ (TyIs f d .Bool ∨ TyIs f d .Term)

/-- The `Prim` row rule of `wf` (`wf.rs:349-431`; results: `prim_results`, complete since M1b).
The arity-checking arms (`IntBitOp`, the bitwise and size builtins) fix their result types in
`primResultTypes`; every other operation follows `primRule`. -/
def PrimTyped (f : ssa.SsaFunction) (op : ssa.PrimOp) (dsts args : List ssa.ValId) : Prop :=
  PrimArgsTyped f op args ∧
    match primResultTypes op with
    | some ts => List.Forall₂ (TyIs f) dsts ts
    | none => (primRule op).Typed f args dsts

/-- The `Prim` rows whose results the row rule types but whose reference primitive returns a value
read out of a term (a map value, a record field, a stack trace payload). `wf` does not type what
is stored into terms (`MapPut*` operands are unchecked), and `ReprOf .Term` looks only at the
outer constructor, so such a result can be a raw machine word. -/
def PrimPending (op : ssa.PrimOp) : Prop :=
  op = .MapGetElements ∨ (∃ keys, op = .GetRecordElements keys) ∨ op = .BuildStacktrace

/-- **Named premise** (open until stored values are typed, see `PrimPending`): every pending `Prim`
row of `f`, when its reference primitive succeeds, yields values with the representation of its
destinations' types. Discharged by Front K's `wf` rule that every operand stored into a term is a
`Term` together with Front C's deep `TermShape` invariant (no raw word inside a reachable term). -/
def PrimPendingSound (f : ssa.SsaFunction) : Prop :=
  ∀ (blk : ssa.SsaBlock), blk ∈ f.blocks.val →
    ∀ dsts op args fail, ssa.SsaInstr.Prim dsts op args fail ∈ blk.instrs.val →
      PrimPending op →
      ∀ {World : Type} (p : Prim) (runtime : Runtime World) (caller : Nat) (process : Process World)
        (vals results : List FullVal) (process' : Process World) (trace : Trace),
        BeamcProofs.Opt.Extracted.CoreToFullSsa.prim op = some p →
        Prim.eval runtime caller process p vals = .values results process' trace →
        List.Forall₂ (TypedVal f) dsts.val results

/-- `wf`'s row rule (`Ctx::instr`, `wf.rs:217-433`). -/
def RowTyped (sigs : Sigs) (f : ssa.SsaFunction) : ssa.SsaInstr → Prop
  | .ConstSmall d _ => ∃ t, IntLike t ∧ TyIs f d t
  | .ConstAtom d _ | .ConstNil d | .ConstLiteral d _ => TyIs f d .Term
  | .ConstFloatBits d _ => TyIs f d .F64 ∨ TyIs f d .Term
  | .BoxI64 d s => TyIs f d .Term ∧ TyIs f s .I64
  | .UnboxI64 d s _ => TyIs f d .I64 ∧ TyIs f s .Term
  | .Add d l r _ | .Sub d l r _ | .Mul d l r _ | .IntDiv d l r _ | .IntRem d l r _ =>
    ∃ t, IntLike t ∧ TyIs f d t ∧ TyIs f l t ∧ TyIs f r t
  | .CmpEq d l r | .CmpLt d l r =>
    (TyIs f d .Bool ∨ TyIs f d .Term) ∧ ∃ t, t ≠ .RawHeapPtr ∧ TyIs f l t ∧ TyIs f r t
  | .MakeTuple d es _ => TyIs f d .Term ∧ AllTy f es.val .Term
  | .TupleGet d t _ => TyIs f d .Term ∧ TyIs f t .Term
  | .MakeCons d h t => TyIs f d .Term ∧ TyIs f h .Term ∧ TyIs f t .Term
  | .ConsHead d l | .ConsTail d l => TyIs f d .Term ∧ TyIs f l .Term
  | .CallDirect ds c xs _ =>
    (∃ ps, sigs.params c = some ps ∧ List.Forall₂ (TyIs f) xs.val ps) ∧
      ∃ rs, sigs.rets c = some rs ∧ List.Forall₂ (TyIs f) ds.val rs
  | .CallBif d _ _ xs _ => TyIs f d .Term ∧ AllTy f xs.val .Term
  | .CallApply d m n xs _ =>
    TyIs f d .Term ∧ TyIs f m .Term ∧ TyIs f n .Term ∧ AllTy f xs.val .Term
  | .Send d p m _ => TyIs f d .Term ∧ TyIs f p .Term ∧ TyIs f m .Term
  | .MakeFun d _ free => TyIs f d .Term ∧ AllTy f free.val .Term
  | .CallFun d g xs _ => TyIs f d .Term ∧ TyIs f g .Term ∧ AllTy f xs.val .Term
  | .RecvPeek d h => TyIs f d .Term ∧ (TyIs f h .Bool ∨ TyIs f h .Term)
  | .Prim ds op xs _ => PrimTyped f op ds.val xs.val
  | .RecvWait .. | .RecvRemove | .RedsCheck _ | .HeapCheck _ | .Line _ => True

/-- An edge passes arguments of the target parameters' types (`wf`'s `edge`). -/
def EdgeTyped (f : ssa.SsaFunction) (target : ssa.BlockId) (args : List ssa.ValId) : Prop :=
  ∃ blk, f.blocks.val[target.val]? = some blk ∧
    List.Forall₂ (fun a p => ∃ t, TyIs f a t ∧ TyIs f p t) args blk.params.val

/-- `wf`'s terminator rule (`Ctx::term`, `wf.rs:437-480`). -/
def TermTyped (sigs : Sigs) (f : ssa.SsaFunction) : ssa.SsaTerm → Prop
  | .Return vs => List.Forall₂ (TyIs f) vs.val f.ret_types.val
  | .Jump t args => EdgeTyped f t args.val
  | .Branch c t ta e ea =>
    (TyIs f c .Bool ∨ TyIs f c .Term) ∧ EdgeTyped f t ta.val ∧ EdgeTyped f e ea.val
  | .Switch _ _ cases d da =>
    (∀ c ∈ cases.val, EdgeTyped f c.target c.args.val) ∧ EdgeTyped f d da.val
  | .TailCallDirect c xs =>
    (∃ ps, sigs.params c = some ps ∧ List.Forall₂ (TyIs f) xs.val ps) ∧
      sigs.rets c = some f.ret_types.val
  | .Raise _ r => TyIs f r .Term
  | .TailCallApply m n xs => TyIs f m .Term ∧ TyIs f n .Term ∧ AllTy f xs.val .Term
  | .TailCallFun g xs => TyIs f g .Term ∧ AllTy f xs.val .Term
  | .TailCallBif _ _ xs => AllTy f xs.val .Term
  | .Unreachable => True

/-- The entry block's parameters have the parameter types (`check_function`), and every row
and terminator of `f` passes the row rules. -/
def WfTyped (sigs : Sigs) (f : ssa.SsaFunction) : Prop :=
  (∃ blk, f.blocks.val[0]? = some blk ∧ List.Forall₂ (TyIs f) blk.params.val f.param_types.val) ∧
  ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
    (∀ ins ∈ blk.instrs.val, RowTyped sigs f ins) ∧ TermTyped sigs f blk.term

end BeamcProofs.SsaSym
