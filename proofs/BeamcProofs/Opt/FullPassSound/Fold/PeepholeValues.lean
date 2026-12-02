import BeamcProofs.Opt.FullPassSound.Shared.ArithmeticFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec
open FactsProofs (gamma)

/-- The boxed operand of a successful raw unbox round trip is its original
mathematical integer, including negative fixnums. -/
theorem box_after_unbox (runtime : Runtime World) (caller : Nat) (process : Process World)
    {term : FullVal} {raw : Int64}
    (unboxed : Prim.eval runtime caller process .unboxI64 [term] = .values [.i64 raw] process []) :
    Prim.eval runtime caller process .boxI64 [.i64 raw] = .values [term] process [] := by
  cases term <;> try (cases unboxed)
  case int value =>
    change (if fixMin ≤ value ∧ value ≤ fixMax
      then PrimOutcome.values [.i64 (Int64.ofInt value)] process []
      else .failed ⟨.error, .atom atomBadarg, .nil⟩ process []) = _ at unboxed
    split at unboxed
    · rename_i fits
      cases unboxed
      have normalized := Int64.toInt_ofInt_of_le (n := value) (by unfold fixMin at fits; omega)
        (by unfold fixMax at fits; omega)
      change PrimOutcome.values [.int (Int64.ofInt value).toInt] process [] = _
      rw [normalized]
    · cases unboxed

/-- When the original raw value is a fixnum, its boxing can be bypassed by
the following unbox. -/
theorem unbox_after_box (runtime : Runtime World) (caller : Nat) (process : Process World)
    (raw : Int64) (fits : fixMin ≤ raw.toInt ∧ raw.toInt ≤ fixMax) :
    Prim.eval runtime caller process .unboxI64 [.int raw.toInt] = .values [.i64 raw] process [] := by
  change (if fixMin ≤ raw.toInt ∧ raw.toInt ≤ fixMax
    then PrimOutcome.values [.i64 (Int64.ofInt raw.toInt)] process []
    else .failed ⟨.error, .atom atomBadarg, .nil⟩ process []) = _
  rw [ite_eq_left fits, Int64.ofInt_toInt]

theorem box_after_float_unbox (runtime : Runtime World) (caller : Nat) (process : Process World)
    {term : FullVal} {bits : UInt64}
    (unboxed : Prim.eval runtime caller process .floatUnbox [term] = .values [.f64 bits] process []) :
    Prim.eval runtime caller process .floatBox [.f64 bits] = .values [term] process [] := by
  cases term <;> cases unboxed
  rfl

theorem float_unbox_after_box (runtime : Runtime World) (caller : Nat) (process : Process World)
    (bits : UInt64) :
    Prim.eval runtime caller process .floatUnbox [.floatBits bits] = .values [.f64 bits] process [] :=
  rfl

theorem tuple_projection_value (runtime : Runtime World) (caller : Nat) (process : Process World)
    {values : List FullVal} {index : Nat} {value : FullVal} (found : values[index]? = some value) :
    Prim.eval runtime caller process (.tupleGet index) [.tuple values] =
      .values [value] process [] := by
  change (match values[index]? with
    | some value => PrimOutcome.values [value] process []
    | none => .malformed) = _
  rw [found]

end BeamcProofs.Opt.FullPassSound.Fold
