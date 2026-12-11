import BeamcProofs.Spec.FullPrim
import BeamcProofs.Opt.FullPassSound.Fold.BitwiseFacts

/-!
# Inline-BIF check

OTP's answers for the BIFs beamc inlines, against the Lean definitions the proofs assume:

* `band` / `bor` / `bxor` / `bnot` / `bsl` / `bsr`: the success relation `BifCallResult`
  (`Opt/FullPassSound/Fold/BitwiseFacts.lean`), i.e. `intLand`, `intLor`, `intXor`,
  `intBnot` and `erlangShiftLeft`;
* `div` / `rem`: the specification, `Prim.eval` of `.intDiv false` / `.intRem false`.

Input (`scripts/specfuzz/bifcheck-gen.py`): `<src> <op> <args...> | V I<int>` or
`| X <class> <reason>`, atoms as `A<hex>` or plain; `src` is `R` (an answer recorded by the
module-level differential), `G` (a generated edge case) or `N` (a non-integer operand, the
operands as Erlang text). Output: one count per verdict:

* `AGREE`: the Lean value (or the specification's exception) equals OTP's;
* `MISMATCH`: it does not (the line is printed);
* `UNCONSTRAINED`: OTP raises and `BifCallResult` describes successful returns only;
* `NOT-EVALUATED`: a shift by more than 2^21 bits, whose power Lean cannot compute here.

This file only parses, prints and calls the Lean definitions: it must not reimplement them.
-/

namespace SpecFuzz.BifCheck

open BeamcProofs.Spec
open BeamcProofs.Opt.FullPassSound.Fold

/-- A runtime for evaluating integer division alone: no atom it names is reached. -/
def runtime : Runtime Unit where
  atoms := ⟨0, 0⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  badfieldAtom := 0
  novalueAtom := 0
  invokeBif := fun w _ => (.raised ⟨.error, .atom atomUndef, .nil⟩, w)
  send := fun w _ _ _ => (.raised ⟨.error, .atom atomBadarg, .nil⟩, w)
  wait := fun w _ _ => (.blocked, w)

def process0 : Process Unit :=
  { pid := ⟨0, 0, 0, 0⟩, reds := 4000, heap := #[], mailbox := {}, world := () }

/-- The specification's integer division: `some (.ok v)`, `some (.error a)` for an
`error`-class exception with atom reason `a`, `none` for anything else. -/
def specDivRem (op : String) (x y : Int) : Option (Except Nat Int) :=
  let prim : Prim := if op == "div" then .intDiv false else .intRem false
  match Prim.eval runtime 0 process0 prim [.int x, .int y] with
  | .values [.int v] _ _ => some (.ok v)
  | .failed ⟨.error, .atom a, _⟩ _ _ => some (.error a)
  | _ => none

def big (k : Int) : Bool := k.natAbs > 2097152

/-- `erlangShiftLeft` with the power taken in `Nat` (GMP): `(2 : Int) ^ n = ((2 ^ n : Nat) : Int)`.
Used for |shift| > 4096, where the interpreted `Int` power is too slow; checked against
`erlangShiftLeft` on sample points at the end of every run. -/
def shiftNat (x k : Int) : Int :=
  if 0 ≤ k then x * Int.ofNat (2 ^ k.toNat) else x.fdiv (Int.ofNat (2 ^ (-k).toNat))

def shiftL (x k : Int) : Int := if k.natAbs > 4096 then shiftNat x k else erlangShiftLeft x k

/-- The `BifCallResult` value: `some v`, or `none` for a shift too large to compute. -/
def bitwise (op : String) (args : List Int) : Option (Option Int) :=
  match op, args with
  | "band", [x, y] => some (some (intLand x y))
  | "bor", [x, y] => some (some (intLor x y))
  | "bxor", [x, y] => some (some (intXor x y))
  | "bnot", [x] => some (some (intBnot x))
  | "bsl", [x, k] => if big k then some none else some (some (shiftL x k))
  | "bsr", [x, k] => if big k then some none else some (some (shiftL x (-k)))
  | _, _ => none

/-- `badarith`, spelt plainly or as `A<hex>`. -/
def isBadarith (r : String) : Bool := r == "badarith" || r == "A6261646172697468"

def verdict (l : String) : String := Id.run do
  let parts := l.splitOn " | "
  let lhs := (parts[0]!).splitOn " "
  let rhs := (parts[1]!).splitOn " "
  let src := lhs[0]!
  let op := lhs[1]!
  let isDivRem := op == "div" || op == "rem"
  if src == "N" then
    -- A non-integer operand: the specification raises `badarith`.
    if isDivRem then
      return (match rhs with
        | ["X", "error", r] => if isBadarith r then s!"AGREE {op} badarith" else s!"MISMATCH {l}"
        | _ => s!"MISMATCH {l}")
    return s!"UNCONSTRAINED {op} error (non-integer)"
  let args := (lhs.drop 2).map String.toInt!
  if isDivRem then
    match args with
    | [x, y] =>
      return (match specDivRem op x y, rhs with
        | some (.ok v), ["V", w] => if (w.dropWhile (· == 'I')).toInt! == v then s!"AGREE {op}" else s!"MISMATCH {l} lean={v}"
        | some (.error a), ["X", "error", r] =>
          if a == atomBadarith && isBadarith r then s!"AGREE {op} badarith" else s!"MISMATCH {l}"
        | _, _ => s!"MISMATCH {l}")
    | _ => return s!"UNKNOWN {l}"
  match rhs with
  | ["V", w] =>
    return (match bitwise op args with
      | some (some v) => if (w.dropWhile (· == 'I')).toInt! == v then s!"AGREE {op}" else s!"MISMATCH {l} lean={v}"
      | some none => s!"NOT-EVALUATED {op} (|shift|>2^21)"
      | none => s!"UNKNOWN {l}")
  | ["X", c, r] =>
    let r := if r == "A73797374656d5f6c696d6974" then "system_limit" else r
    return s!"UNCONSTRAINED {op} {c}:{r}"
  | _ => return s!"UNKNOWN {l}"

end SpecFuzz.BifCheck

open SpecFuzz.BifCheck in
def main (argv : List String) : IO UInt32 := do
  let lines ← IO.FS.lines argv.head!
  let mut tally : Std.HashMap String Nat := {}
  let mut bad := 0
  for l in lines do
    if l.isEmpty || l.startsWith "#" then continue
    let key := verdict l
    if key.startsWith "MISMATCH" || key.startsWith "UNKNOWN" then bad := bad + 1
    tally := tally.insert key (tally.getD key 0 + 1)
  let mut same := 0
  for x in [0, 1, -1, 12345678901234567890, -98765432109876543210] do
    for k in [0, 1, -1, 63, -63, 64, -64, 4000, -4000] do
      if shiftNat x k == BeamcProofs.Opt.FullPassSound.Fold.erlangShiftLeft x k then same := same + 1
  IO.println s!"shiftNat = erlangShiftLeft on {same}/45 sample points"
  for (k, n) in tally.toList.toArray.qsort (fun a b => a.1 < b.1) do
    IO.println s!"{n}\t{k}"
  return (if bad == 0 && same == 45 then 0 else 1)
