import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftRecordFamily

/-! # The two segment lists of a `bs_create_bin` build alike

The source and the linked row of a `bs_create_bin` do not have the same segments: the source reads no size for an
appended binary (`.defaultSize`), the linked row reads one and ignores it (`.wholeFromOperand`). `SegPair` pairs the
segments with the values they read, `BinPairs` pairs whole lists, and paired lists build the same bits, fail
together and raise the same exception (`create_agree`).
-/

namespace BeamcProofs.Top.LiftBitCreatePairs

open Aeneas Aeneas.Std Spec FullMachine
open BeamcProofs.Top.LiftRecordFamily (OutcomeAgree)

open private SegmentSize.resolve SegmentSize.unit codepoint BinSegment.shape from BeamcProofs.Spec.FullBinary

set_option maxHeartbeats 1000000

variable {World : Type}

/-- A source segment with the values it reads, against the linked one with its values. -/
inductive SegPair : BinSegment → List FullVal → BinSegment → List FullVal → Prop
  | string (bytes : List UInt8) : SegPair (.string bytes) [] (.string bytes) []
  | integer (unit : Nat) (endian : Endian) (value size : FullVal) :
      SegPair (.integer (.fromOperand unit) endian) [value, size] (.integer (.fromOperand unit) endian) [value, size]
  | float (unit : Nat) (endian : Endian) (value size : FullVal) :
      SegPair (.float (.fromOperand unit) endian) [value, size] (.float (.fromOperand unit) endian) [value, size]
  | sized (unit : Nat) (value size : FullVal) :
      SegPair (.bits (.fromOperand unit)) [value, size] (.bits (.fromOperand unit)) [value, size]
  | whole (unit : Nat) (value size : FullVal) :
      SegPair (.bits (.wholeFromOperand unit)) [value, size] (.bits (.wholeFromOperand unit)) [value, size]
  | appended (unit : Nat) (value size : FullVal) :
      SegPair (.bits (.defaultSize unit)) [value] (.bits (.wholeFromOperand unit)) [value, size]
  | utf8 (value : FullVal) : SegPair .utf8 [value] .utf8 [value]
  | utf16 (endian : Endian) (value : FullVal) : SegPair (.utf16 endian) [value] (.utf16 endian) [value]
  | utf32 (endian : Endian) (value : FullVal) : SegPair (.utf32 endian) [value] (.utf32 endian) [value]

/-- Paired segment lists, with all the values they read. -/
inductive BinPairs : List BinSegment → List FullVal → List BinSegment → List FullVal → Prop
  | nil : BinPairs [] [] [] []
  | cons {a b : BinSegment} {xs ys us vs : List FullVal} {as bs : List BinSegment} :
      SegPair a xs b ys → BinPairs as us bs vs → BinPairs (a :: as) (xs ++ us) (b :: bs) (ys ++ vs)

/-- Paired segments emit the same bits, or both fail, and leave the values after their own. -/
theorem emit_pair (allAtom : Nat) {a b : BinSegment} {xs ys : List FullVal} (pair : SegPair a xs b ys) :
    ∃ part : Option BitSlice, ∀ us vs : List FullVal,
      a.emit allAtom (xs ++ us) = part.map (fun bits => (bits, us)) ∧
      b.emit allAtom (ys ++ vs) = part.map (fun bits => (bits, vs)) := by
  cases pair with
  | string bytes => exact ⟨some (BitSlice.ofBytes bytes), fun us vs => ⟨rfl, rfl⟩⟩
  | integer unit endian value size =>
    cases value with
    | int n =>
      cases w : createWidth size unit with
      | none => exact ⟨none, fun us vs => by simp [BinSegment.emit, SegmentSize.resolve, w]⟩
      | some width =>
        exact ⟨some (BitSlice.encodeInteger endian width n), fun us vs => by
          simp [BinSegment.emit, SegmentSize.resolve, w]⟩
    | _ => exact ⟨none, fun us vs => ⟨rfl, rfl⟩⟩
  | float unit endian value size =>
    cases w : createWidth size unit with
    | none => exact ⟨none, fun us vs => by simp [BinSegment.emit, SegmentSize.resolve, w]⟩
    | some width =>
      cases e : BinaryFloat.encode width endian value with
      | none => exact ⟨none, fun us vs => by simp [BinSegment.emit, SegmentSize.resolve, w, e]⟩
      | some bits => exact ⟨some bits, fun us vs => by simp [BinSegment.emit, SegmentSize.resolve, w, e]⟩
  | sized unit value size =>
    cases value with
    | bitstring slice =>
      cases w : createWidth size unit with
      | none => exact ⟨none, fun us vs => by simp [BinSegment.emit, SegmentSize.resolve, w]⟩
      | some width =>
        exact ⟨slice.extract 0 width, fun us vs => by simp [BinSegment.emit, SegmentSize.resolve, w]⟩
    | _ => exact ⟨none, fun us vs => ⟨rfl, rfl⟩⟩
  | whole unit value size =>
    cases value with
    | bitstring slice =>
      by_cases fits : slice.bits.length % max 1 unit = 0
      · exact ⟨some slice, fun us vs => ⟨if_pos fits, if_pos fits⟩⟩
      · exact ⟨none, fun us vs => ⟨if_neg fits, if_neg fits⟩⟩
    | _ => exact ⟨none, fun us vs => ⟨rfl, rfl⟩⟩
  | appended unit value size =>
    cases value with
    | bitstring slice =>
      by_cases fits : slice.bits.length % max 1 unit = 0
      · exact ⟨some slice, fun us vs => ⟨if_pos fits, if_pos fits⟩⟩
      · exact ⟨none, fun us vs => ⟨if_neg fits, if_neg fits⟩⟩
    | _ => exact ⟨none, fun us vs => ⟨rfl, rfl⟩⟩
  | utf8 value =>
    refine ⟨(BinSegment.emit allAtom .utf8 [value]).map Prod.fst, fun us vs => ?_⟩
    cases c : codepoint value <;> simp [BinSegment.emit, c]
  | utf16 endian value =>
    refine ⟨(BinSegment.emit allAtom (.utf16 endian) [value]).map Prod.fst, fun us vs => ?_⟩
    cases c : codepoint value with
    | none => simp [BinSegment.emit, c]
    | some cp => by_cases small : cp < 0x10000 <;> simp [BinSegment.emit, c, small]
  | utf32 endian value =>
    refine ⟨(BinSegment.emit allAtom (.utf32 endian) [value]).map Prod.fst, fun us vs => ?_⟩
    cases c : codepoint value <;> simp [BinSegment.emit, c]

/-- Paired segments give the size phase the same answer, or both pass it on. -/
theorem limit_pair {a b : BinSegment} {xs ys : List FullVal} (pair : SegPair a xs b ys) :
    ∃ stop : Option Bool, ∀ (as bs : List BinSegment) (us vs : List FullVal),
      BinSegment.systemLimit (a :: as) (xs ++ us) = stop.getD (BinSegment.systemLimit as us) ∧
      BinSegment.systemLimit (b :: bs) (ys ++ vs) = stop.getD (BinSegment.systemLimit bs vs) := by
  have sized : ∀ (size : FullVal) (unit : Nat), ∃ stop : Option Bool, ∀ rest : Bool,
      (if (createWidth size unit).isSome then rest else createWidthLimited size unit) = stop.getD rest := by
    intro size unit
    cases createWidth size unit with
    | none => exact ⟨some (createWidthLimited size unit), fun _ => rfl⟩
    | some _ => exact ⟨none, fun _ => rfl⟩
  cases pair with
  | integer unit _ _ size | float unit _ _ size | sized unit _ size =>
    obtain ⟨stop, shape⟩ := sized size unit
    exact ⟨stop, fun as bs us vs => ⟨shape _, shape _⟩⟩
  | _ => exact ⟨none, fun as bs us vs => ⟨rfl, rfl⟩⟩

/-- Paired lists build the same bits, or both fail. -/
theorem build_pairs (allAtom : Nat) {as bs : List BinSegment} {us vs : List FullVal}
    (pairs : BinPairs as us bs vs) : BinSegment.build allAtom bs vs = BinSegment.build allAtom as us := by
  induction pairs with
  | nil => rfl
  | @cons a b xs ys us vs as bs pair _ ih =>
    obtain ⟨part, emits⟩ := emit_pair allAtom pair
    simp only [BinSegment.build, (emits us vs).1, (emits us vs).2]
    cases part with
    | none => rfl
    | some bits => simp [ih]

/-- Paired lists agree on whether the failure is a `system_limit`. -/
theorem limit_pairs {as bs : List BinSegment} {us vs : List FullVal} (pairs : BinPairs as us bs vs) :
    BinSegment.systemLimit bs vs = BinSegment.systemLimit as us := by
  induction pairs with
  | nil => rfl
  | @cons a b xs ys us vs as bs pair _ ih =>
    obtain ⟨stop, limits⟩ := limit_pair pair
    rw [(limits as bs us vs).1, (limits as bs us vs).2, ih]

/-- The construction, as its build and its exception. -/
theorem create_eval (runtime : Runtime World) (caller : Nat) (process : Process World)
    (segments : List BinSegment) (values : List FullVal) :
    (Prim.bsCreateBin segments).eval runtime caller process values =
      match BinSegment.build runtime.allAtom segments values with
      | some bits => .values [.bitstring ⟨bits⟩] process
      | none => .failed (bsCreateBinFailure segments values) process := by
  first
    | rfl
    | (cases values <;> rfl)
    | simp only [Prim.eval]

/-- **The source construction and the linked one agree** on paired segments and values. -/
theorem create_agree (runtime : Runtime World) (caller : Nat) {as bs : List BinSegment} {us vs : List FullVal}
    (pairs : BinPairs as us bs vs) {p q : Process World} (same : { p with reds := 0 } = { q with reds := 0 }) :
    OutcomeAgree 1 ((Prim.bsCreateBin as).eval runtime caller p us)
      ((Prim.bsCreateBin bs).eval runtime caller q vs) := by
  rw [create_eval, create_eval, build_pairs runtime.allAtom pairs]
  cases BinSegment.build runtime.allAtom as us with
  | some bits => exact .values _ _ _ rfl same
  | none =>
    have exception : bsCreateBinFailure bs vs = bsCreateBinFailure as us := by
      unfold bsCreateBinFailure
      rw [limit_pairs pairs]
    dsimp only
    rw [exception]
    exact .failed _ _ _ same

/-- A construction that fails keeps the process. -/
theorem create_keeps {runtime : Runtime World} {caller : Nat} {segments : List BinSegment} {values : List FullVal}
    (q : Process World) (exc : Exception) (proc : Process World) (trace : Trace)
    (run : (Prim.bsCreateBin segments).eval runtime caller q values = .failed exc proc trace) : proc = q := by
  rw [create_eval] at run
  cases build : BinSegment.build runtime.allAtom segments values with
  | some bits => rw [build] at run; cases run
  | none => rw [build] at run; cases run; rfl

end BeamcProofs.Top.LiftBitCreatePairs
