import BeamcProofs.Spec.FullValue

namespace BeamcProofs.Spec.FullVal

/-- Finite binary64 values scaled by 2^1074, the denominator of the
smallest subnormal. The same scale can represent every Erlang integer. -/
private def scaledFloat (bits : UInt64) : Option Int :=
  let word := bits.toNat
  let exponent := (word >>> 52) &&& 2047
  let fraction := word &&& (2 ^ 52 - 1)
  if exponent = 2047 then none
  else
    let magnitude := Int.ofNat (if exponent = 0 then fraction else
      (2 ^ 52 + fraction) <<< (exponent - 1))
    some (if word.testBit 63 then -magnitude else magnitude)

private def rank : FullVal → Option Nat
  | .int _ | .floatBits _ => some 0
  | .atom _ => some 1
  | .ref _ => some 2
  | .fn .. => some 3
  | .port _ => some 4
  | .pid _ => some 5
  | .tuple _ => some 6
  | .record .. => some 7
  | .map _ => some 8
  | .nil => some 9
  | .cons .. => some 10
  | .bitstring _ => some 11
  | _ => none

private def thenCompare (first : Ordering) (rest : Unit → Option Ordering) : Option Ordering :=
  if first = .eq then rest () else some first

private def lex (cmp : α → α → Option Ordering) : List α → List α → Option Ordering
  | [], [] => some .eq
  | [], _ :: _ => some .lt
  | _ :: _, [] => some .gt
  | a :: as, b :: bs => do
    let order ← cmp a b
    thenCompare order (fun _ => lex cmp as bs)

private def atoms (names : List String) (a b : Nat) : Option Ordering :=
  if a = b then some .eq else do
    return compare (← names[a]?) (← names[b]?)

private def compareWithFuel (names : List String) : Nat → FullVal → FullVal → Option Ordering
  | 0, _, _ => none
  | n + 1, lhs, rhs => do
    let lhsRank ← rank lhs
    let rhsRank ← rank rhs
    let recur := compareWithFuel names n
    thenCompare (compare lhsRank rhsRank) fun _ => do
      match lhs, rhs with
      | .int a, .int b => some (compare a b)
      | .floatBits a, .floatBits b => return compare (← scaledFloat a) (← scaledFloat b)
      | .int a, .floatBits b => return compare (a * 2 ^ 1074) (← scaledFloat b)
      | .floatBits a, .int b => return compare (← scaledFloat a) (b * 2 ^ 1074)
      | .atom a, .atom b => atoms names a b
      | .pid a, .pid b =>
        thenCompare (← atoms names a.node b.node) fun _ =>
          some ((compare a.serial b.serial).then ((compare a.id b.id).then
            (compare a.creation b.creation)))
      | .port a, .port b =>
        thenCompare (← atoms names a.node b.node) fun _ =>
          some ((compare a.creation b.creation).then (compare a.id b.id))
      | .cons head tail, .cons head' tail' =>
        thenCompare (← recur head head') fun _ => recur tail tail'
      | .tuple elems, .tuple elems' =>
        thenCompare (compare elems.length elems'.length) fun _ => lex recur elems elems'
      | .bitstring a, .bitstring b => lex (fun a b => some (compare a b)) a.bits b.bits
      | .nil, .nil => some .eq
      -- OTP 29.1.2 `erts_cmp_compound` (`utils.c:1878-1953`): module, name,
      -- the exported flag (false first), field count, the keys in definition
      -- order, then the values in definition order.
      | .record m n v fields, .record m' n' v' fields' =>
        let exported : RecordVisibility → Nat
          | .privateFields => 0
          | .exportedFields => 1
        thenCompare (← atoms names m m') fun _ => do
          thenCompare (← atoms names n n') fun _ =>
            thenCompare (compare (exported v) (exported v')) fun _ =>
              thenCompare (compare fields.length fields'.length) fun _ => do
                thenCompare (← lex (atoms names) (fields.map Prod.fst) (fields'.map Prod.fst))
                  fun _ => lex recur (fields.map Prod.snd) (fields'.map Prod.snd)
      | _, _ => if lhs.exactEq rhs then some .eq else none

mutual

private def comparisonDepth : FullVal → Nat
  | .cons h t => 1 + max (comparisonDepth h) (comparisonDepth t)
  | .tuple elems => 1 + comparisonDepthList elems
  | .record _ _ _ fields => 1 + comparisonDepthFields fields
  | _ => 1

private def comparisonDepthList : List FullVal → Nat
  | [] => 0
  | value :: values => max (comparisonDepth value) (comparisonDepthList values)

private def comparisonDepthFields : List (Nat × FullVal) → Nat
  | [] => 0
  | (_, value) :: fields => max (comparisonDepth value) (comparisonDepthFields fields)

end

/-- Standard term order for the represented numeric and structural terms.
Unrepresented order metadata, such as the creation data for distinct funs,
leaves the comparison undefined. -/
def compareTerm (names : List String) (lhs rhs : FullVal) : Option Ordering :=
  compareWithFuel names (comparisonDepth lhs) lhs rhs

/-- Two records that differ only in the exported flag are distinct, and the
private one orders first (OTP 29.1.2 `utils.c:1181`, `utils.c:1878-1953`). -/
theorem record_exported_flag_distinguishes :
    (FullVal.record 0 1 .privateFields []).exactEq (.record 0 1 .exportedFields []) = false ∧
    compareTerm ["m", "r"] (.record 0 1 .privateFields []) (.record 0 1 .exportedFields []) =
      some .lt := by
  constructor
  · unfold FullVal.exactEq; rfl
  · first | rfl | decide

end BeamcProofs.Spec.FullVal
