import BeamcProofs.Opt.Extracted.CoreToFullSsaExt
import BeamcProofs.Sim.BeamToSsa.LiftSsaExt

/-!
# `programExt` and the lift-side rows

`LiftSsaExt` shares the production helpers of `CoreToFullSsaExt` (exception
classes, handler edges, call edges, bit-syntax descriptors, switch keys,
exception targets). Two of its definitions still have their own types: its
primitive type `LiftSsaExt.Primitive`, which carries `ssa.CmpOp`, and its
select kind `ssa.SwitchKind`. The lemmas below pin them to `ExtPrim` and
`SelectKind` until the lift rows switch to the `FullSsa` types. `toExt` and
`ofExt` correspond constructor by constructor and are mutually inverse.
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Sim.BeamToSsa

def cmpOfExt : ExtCmp → ssa.CmpOp
  | .eqExact => .EqExact
  | .neExact => .NeExact
  | .eq => .Eq
  | .ne => .Ne
  | .lt => .Lt
  | .ge => .Ge

theorem cmpOfExt_extCmp (k : ssa.CmpOp) : cmpOfExt (extCmp k) = k := by cases k <;> rfl
theorem extCmp_cmpOfExt (k : ExtCmp) : extCmp (cmpOfExt k) = k := by cases k <;> rfl

/-- A lift primitive as a `FullSsa` extended primitive. -/
def toExt : LiftSsaExt.Primitive → ExtPrim
  | .reference op => .reference op
  | .comparison names op => .comparison names (extCmp op)
  | .isAtom => .isAtom
  | .isTuple => .isTuple
  | .isMap => .isMap
  | .isCons => .isCons
  | .isNil => .isNil
  | .makeCons => .makeCons
  | .bsSkipInteger unit => .bsSkipInteger unit
  | .bsTestTail width => .bsTestTail width
  | .tupleArity count => .tupleArity count
  | .checkTimeout => .checkTimeout
  | .raise kind => .raise kind
  | .test op boxed => .test op boxed
  | .boxBool inner => .boxBool (toExt inner)

def ofExt : ExtPrim → LiftSsaExt.Primitive
  | .reference op => .reference op
  | .comparison names op => .comparison names (cmpOfExt op)
  | .isAtom => .isAtom
  | .isTuple => .isTuple
  | .isMap => .isMap
  | .isCons => .isCons
  | .isNil => .isNil
  | .makeCons => .makeCons
  | .bsSkipInteger unit => .bsSkipInteger unit
  | .bsTestTail width => .bsTestTail width
  | .tupleArity count => .tupleArity count
  | .checkTimeout => .checkTimeout
  | .raise kind => .raise kind
  | .test op boxed => .test op boxed
  | .boxBool inner => .boxBool (ofExt inner)

theorem ofExt_toExt (p : LiftSsaExt.Primitive) : ofExt (toExt p) = p := by
  induction p <;> simp_all [toExt, ofExt, cmpOfExt_extCmp]

theorem toExt_ofExt (p : ExtPrim) : toExt (ofExt p) = p := by
  induction p <;> simp_all [toExt, ofExt, extCmp_cmpOfExt]

/-- A lift primitive evaluates as its `FullSsa` extended primitive. -/
theorem eval_toExt {World : Type} (runtime : Runtime World) (caller : Nat) (process : Process World) :
    ∀ (p : LiftSsaExt.Primitive) (args : List FullVal),
      (toExt p).eval runtime caller process args = p.eval runtime caller process args := by
  intro p
  induction p with
  | boxBool inner ih =>
    intro args
    simp only [toExt, FullSsa.ExtPrim.eval, LiftSsaExt.Primitive.eval, ih]
    cases LiftSsaExt.Primitive.eval runtime caller process inner args with
    | values defs next events =>
      rcases defs with _ | ⟨v, _ | ⟨w, rest⟩⟩ <;> (try cases v) <;> rfl
    | _ => rfl
  | comparison names kind =>
    intro args
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> try rfl
    cases kind <;> rfl
  | reference | test | bsTestTail => intro args; rfl
  | _ =>
    intro args
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;> rfl

/-- Both sides give the same primitive table. -/
theorem liftPrim_eq (names : ExtCtx) (op : ssa.PrimOp) :
    LiftSsaExt.prim names op = (primExt names op).map ofExt := by
  unfold LiftSsaExt.prim primExt
  cases prim op with
  | some old => rfl
  | none =>
    cases op
    case Cmp k => simp [ofExt, cmpOfExt_extCmp]
    case TypeTest t => cases t <;> rfl
    case BsGet k u fl =>
      cases k <;> first | rfl | simp [Option.map_map, Function.comp_def, ofExt]
    case BsSkip k u fl => cases k <;> rfl
    case FloatArith f => cases f <;> rfl
    case Raise tag => simp [Option.map_map, Function.comp_def, ofExt]
    case BsCreateBin u segs => simp [Option.map_map, Function.comp_def, ofExt]
    case PutRecord record create keys => simp [Option.map_map, Function.comp_def, ofExt]
    all_goals rfl

theorem liftPrim_some_iff {names : ExtCtx} {op : ssa.PrimOp} {p : LiftSsaExt.Primitive} :
    LiftSsaExt.prim names op = some p ↔ primExt names op = some (toExt p) := by
  rw [liftPrim_eq]
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [he, toExt_ofExt]
  · intro h
    rw [h]
    simp [ofExt_toExt]

/-- Both sides read the same operands. -/
theorem liftPrimitiveWithOperands_eq (names : ExtCtx) (op : ssa.PrimOp) (args : List Operand) :
    LiftSsaExt.primitiveWithOperands names op args =
      (primitiveWithOperands names op args).map fun (p, operands) => (ofExt p, operands) := by
  unfold LiftSsaExt.primitiveWithOperands primitiveWithOperands
  rw [liftPrim_eq]
  cases primExt names op with
  | some p => rfl
  | none =>
    cases op
    case BsCreateBin u segs =>
      simp only [Option.map_none, Option.bind_eq_bind]
      cases createBinWithUtf segs.val args with
      | none => rfl
      | some r => rfl
    all_goals rfl

/-- Both sides pick the same result representation. -/
theorem toExt_boxResult (f : ssa.SsaFunction) (dsts : List ssa.ValId) (p : LiftSsaExt.Primitive) :
    toExt (LiftSsaExt.boxResult f dsts p) = boxResult f dsts (toExt p) := by
  cases p <;> by_cases boxed : boxedFor f dsts = true <;>
    simp [LiftSsaExt.boxResult, boxResult, toExt, LiftSsaExt.Primitive.producesBool,
      extProducesBool, boxed]

/-- The lift terminator translation is `termExt`. -/
theorem liftTerm_eq : @LiftSsaExt.term = @termExt := by
  funext f base entry control link
  cases control <;> rfl

/-- The lift select destination is the `FullSsa` one under `selectKind`. -/
theorem liftSelectDestination_eq {α : Type} (kind : ssa.SwitchKind) (value : FullVal)
    (cases : List (FullVal × α)) (fallback : α) :
    LiftSsaExt.selectDestination kind value cases fallback =
      selectDestination (selectKind kind) value cases fallback := by
  cases kind <;> rfl

end BeamcProofs.Opt.Extracted.CoreToFullSsa
