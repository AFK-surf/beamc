import BeamcProofs.Opt.FullPassSound.ReachingDefs

namespace BeamcProofs.Opt.FullPassSound.DualAbi

open Spec FullMachine FullSsa

def convertArgument : CallRep → FullVal → Option FullVal
  | .term, value => if CallRep.accepts .term value then some value else none
  | .i64, .int value =>
    if fixMin ≤ value ∧ value ≤ fixMax then some (.i64 (Int64.ofInt value)) else none
  | .f64, .floatBits bits => some (.f64 bits)
  | _, _ => none

def argumentOp : CallRep → Prim
  | .term => .move
  | .i64 => .unboxI64
  | .f64 => .floatUnbox

def resultOp : CallRep → Prim
  | .term => .move
  | .i64 => .boxI64
  | .f64 => .floatBox

theorem convertArgument_accepts {rep : CallRep} {boxed raw : FullVal}
    (converted : convertArgument rep boxed = some raw) : rep.accepts raw = true := by
  cases rep with
  | term =>
    change (if CallRep.accepts .term boxed then some boxed else none) = some raw at converted
    by_cases accepted : CallRep.accepts .term boxed
    · rw [ite_eq_left accepted, Option.some.injEq] at converted
      simpa only [← converted] using accepted
    · simp [accepted] at converted
  | i64 =>
    cases boxed <;> simp only [convertArgument, reduceCtorEq] at converted
    case int value =>
      by_cases fits : fixMin ≤ value ∧ value ≤ fixMax
      · rw [ite_eq_left fits, Option.some.injEq] at converted
        subst raw
        rfl
      · simp [fits] at converted
  | f64 =>
    cases boxed <;> simp only [convertArgument, reduceCtorEq] at converted
    case floatBits bits =>
      obtain ⟨rfl⟩ := converted
      rfl

/-- A successful wrapper conversion is silent and reversible. An integer
outside the fixnum guard has no worker argument and must use the generic path. -/
theorem convertArgument_roundtrip (runtime : Runtime World) (caller : Nat)
    (process : Process World) {rep : CallRep} {boxed raw : FullVal}
    (converted : convertArgument rep boxed = some raw) :
    Prim.eval runtime caller process (argumentOp rep) [boxed] = .values [raw] process [] ∧
      Prim.eval runtime caller process (resultOp rep) [raw] = .values [boxed] process [] := by
  cases rep with
  | term =>
    change (if CallRep.accepts .term boxed then some boxed else none) = some raw at converted
    by_cases accepted : CallRep.accepts .term boxed
    · rw [ite_eq_left accepted, Option.some.injEq] at converted
      subst raw
      exact ⟨rfl, rfl⟩
    · simp [accepted] at converted
  | i64 =>
    cases boxed <;> simp only [convertArgument, reduceCtorEq] at converted
    case int value =>
      by_cases fits : fixMin ≤ value ∧ value ≤ fixMax
      · rw [ite_eq_left fits, Option.some.injEq] at converted
        subst raw
        refine ⟨by simp [Prim.eval, argumentOp, fits], ?_⟩
        have signed : -(2 ^ 63 : Int) ≤ value ∧ value < 2 ^ 63 := by
          unfold fixMin fixMax at fits
          omega
        change PrimOutcome.values [.int (Int64.ofInt value).toInt] process [] = _
        rw [Int64.toInt_ofInt_of_le signed.1 signed.2]
      · simp [fits] at converted
  | f64 =>
    cases boxed <;> simp only [convertArgument, reduceCtorEq] at converted
    case floatBits bits =>
      obtain ⟨rfl⟩ := converted
      exact ⟨rfl, rfl⟩

def convertArguments : List CallRep → List FullVal → Option (List FullVal)
  | [], [] => some []
  | rep :: reps, boxed :: boxes => do
    let raw ← convertArgument rep boxed
    let rest ← convertArguments reps boxes
    pure (raw :: rest)
  | _, _ => none

theorem convertArguments_accepts {reps : List CallRep} {boxed raw : List FullVal}
    (converted : convertArguments reps boxed = some raw) : CallRep.acceptsAll reps raw = true := by
  induction reps generalizing boxed raw with
  | nil =>
    cases boxed <;> simp [convertArguments] at converted
    subst raw
    rfl
  | cons rep reps ih =>
    cases boxed with
    | nil => simp [convertArguments] at converted
    | cons boxed boxes =>
      cases head : convertArgument rep boxed with
      | none => simp [convertArguments, head] at converted
      | some value =>
        cases tail : convertArguments reps boxes with
        | none => simp [convertArguments, head, tail] at converted
        | some values =>
          simp [convertArguments, head, tail] at converted
          subst raw
          simp [CallRep.acceptsAll, convertArgument_accepts head, ih tail]

end BeamcProofs.Opt.FullPassSound.DualAbi
