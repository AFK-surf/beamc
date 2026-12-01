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
      | _, _ => if lhs.exactEq rhs then some .eq else none

mutual

private def comparisonDepth : FullVal → Nat
  | .cons h t => 1 + max (comparisonDepth h) (comparisonDepth t)
  | .tuple elems => 1 + comparisonDepthList elems
  | _ => 1

private def comparisonDepthList : List FullVal → Nat
  | [] => 0
  | value :: values => max (comparisonDepth value) (comparisonDepthList values)

end

/-- Standard term order for the represented numeric and structural terms.
Unrepresented order metadata, such as the creation data for distinct funs,
leaves the comparison undefined. -/
def compareTerm (names : List String) (lhs rhs : FullVal) : Option Ordering :=
  compareWithFuel names (comparisonDepth lhs) lhs rhs

end BeamcProofs.Spec.FullVal
