import BeamcProofs.Opt.Extracted.SpecretSimulation

namespace BeamcProofs.Opt.Extracted.DualAbi

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Ssa (bind_eq_ok push_ok)

variable {World : Type}

/-- A production float conversion has a single source, a single destination
and no exception edge. -/
def FloatConversion (op : ssa.PrimOp) (dst src : ssa.ValId) : ssa.SsaInstr → Prop
  | .Prim dsts actual args fail =>
    actual = op ∧ dsts.val = [dst] ∧ args.val = [src] ∧ fail = none
  | _ => False

/-- A worker argument or wrapper result is reboxed only where the old
signature used a Term and the new signature uses a raw number. -/
inductive BoxConversion (requested : ssa.ValType) (original : Option ssa.ValType) (raw : ssa.ValId) :
    List ssa.SsaInstr → ssa.ValId → Prop where
  | unchanged : requested ≠ .I64 ∧ requested ≠ .F64 ∨ original ≠ some .Term →
      BoxConversion requested original raw [] raw
  | integer (boxed : ssa.ValId) : requested = .I64 → original = some .Term →
      BoxConversion requested original raw [.BoxI64 boxed raw] boxed
  | float {boxed : ssa.ValId} {instr : ssa.SsaInstr} : requested = .F64 → original = some .Term →
      FloatConversion .FloatBox boxed raw instr → BoxConversion requested original raw [instr] boxed

theorem singleton_values {value : ssa.ValId} {out : alloc.vec.Vec ssa.ValId}
    (run : opt.dualabi.singleton value = ok out) : out.val = [value] :=
  push_ok _ _ _ run

theorem float_box_shape {dst src : ssa.ValId} {out : ssa.SsaInstr}
    (run : opt.dualabi.float_box dst src = ok out) : FloatConversion .FloatBox dst src out := by
  simp only [opt.dualabi.float_box] at run
  obtain ⟨_, dsts, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, args, result⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective result
  exact ⟨rfl, singleton_values dsts, singleton_values args, rfl⟩

theorem float_unbox_shape {dst src : ssa.ValId} {out : ssa.SsaInstr}
    (run : opt.dualabi.float_unbox dst src = ok out) : FloatConversion .FloatUnbox dst src out := by
  simp only [opt.dualabi.float_unbox] at run
  obtain ⟨_, dsts, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, args, result⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective result
  exact ⟨rfl, singleton_values dsts, singleton_values args, rfl⟩

theorem float_projection (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (link : CoreToFullSsa.Link) {op : ssa.PrimOp} {prim : Prim} {dst src : ssa.ValId} {code : ssa.SsaInstr}
    (shape : FloatConversion op dst src code) (operation : CoreToFullSsa.prim op = some prim) :
    CoreToFullSsa.instr f base entry code link =
      some (.prim ⟨CoreToFullSsa.resultRep f [dst] prim, [CoreToFullSsa.operand entry src],
        [CoreToFullSsa.slot entry dst], none⟩) := by
  cases code <;> try contradiction
  rename_i dsts actual args fail
  obtain ⟨rfl, dstsEq, argsEq, rfl⟩ := shape
  simp [CoreToFullSsa.instr, operation, dstsEq, argsEq]
  cases actual
  all_goals (try (rename_i kind; cases kind))
  all_goals first
    | rfl
    | (simp_all [CoreToFullSsa.prim]; done)
    | (simp [CoreToFullSsa.prim] at operation)

theorem int_roundtrip (runtime : Runtime World) (caller : Nat) (process : Process World)
    (value : Int) (range : fixMin ≤ value ∧ value ≤ fixMax) :
    Prim.eval runtime caller process .unboxI64 [.int value] = .values [.i64 (Int64.ofInt value)] process ∧
    Prim.eval runtime caller process .boxI64 [.i64 (Int64.ofInt value)] = .values [.int value] process := by
  have unboxed : Prim.eval runtime caller process .unboxI64 [.int value] =
      .values [.i64 (Int64.ofInt value)] process := by
    change (if _ then _ else _) = _
    rw [ite_eq_left range]
  refine ⟨unboxed, ?_⟩
  have original := Specret.unbox_shadow runtime caller process unboxed
  change PrimOutcome.values [.int (Int64.ofInt value).toInt] process = _
  rw [← original]

theorem float_roundtrip (runtime : Runtime World) (caller : Nat) (process : Process World) (bits : UInt64) :
    Prim.eval runtime caller process (.isFloat false) [.floatBits bits] = .values [.bool true] process ∧
    Prim.eval runtime caller process .floatUnbox [.floatBits bits] = .values [.f64 bits] process ∧
    Prim.eval runtime caller process .floatBox [.f64 bits] = .values [.floatBits bits] process :=
  ⟨rfl, rfl, rfl⟩

/-- The worker reads the original value unchanged or receives the raw
representation of the same fixnum or IEEE-754 bits. -/
inductive CallValue : CallRep → FullVal → FullVal → Prop where
  | unchanged {rep : CallRep} {value : FullVal} : rep.accepts value = true → CallValue rep value value
  | integer {value : Int} : fixMin ≤ value ∧ value ≤ fixMax →
      CallValue .i64 (.int value) (.i64 (Int64.ofInt value))
  | float (bits : UInt64) : CallValue .f64 (.floatBits bits) (.f64 bits)

theorem CallValue.accepted {rep : CallRep} {boxed raw : FullVal} (link : CallValue rep boxed raw) :
    rep.accepts raw = true := by
  cases link with
  | unchanged h => exact h
  | integer _ => rfl
  | float _ => rfl

/-- Every operand of the linked worker call meets its projected ABI. -/
inductive CallValues : List CallRep → List FullVal → List FullVal → Prop where
  | nil : CallValues [] [] []
  | cons {rep boxed raw reps oldValues newValues} : CallValue rep boxed raw →
      CallValues reps oldValues newValues → CallValues (rep :: reps) (boxed :: oldValues) (raw :: newValues)

theorem CallValues.accepted {reps : List CallRep} {boxed raw : List FullVal}
    (linked : CallValues reps boxed raw) : CallRep.acceptsAll reps raw = true := by
  induction linked with
  | nil => rfl
  | cons item _ ih => simp only [CallRep.acceptsAll, item.accepted, ih, Bool.and_self]

end BeamcProofs.Opt.Extracted.DualAbi
