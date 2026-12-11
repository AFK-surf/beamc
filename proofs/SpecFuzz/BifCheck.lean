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
* `NOT-EVALUATED`: a left shift of a non-zero operand by more than 2^21 bits (`shift`).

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

/-- `erlangShiftLeft` computed without the interpreted `Int` power (`(2 : Int) ^ n` multiplies
`n` times): right shifts by `Int.shiftRight` and left shifts by the `Nat` power (GMP), both
proved equal to `erlangShiftLeft` below (`shift_sound`). `none`: a left shift of a non-zero
operand by more than 2^21 bits, whose result is not computed here (OTP raises
`system_limit` for these). -/
def shift (x k : Int) : Option Int :=
  if k < 0 then some (x >>> (-k).toNat)
  else if x = 0 then some 0
  else if k > 2097152 then none
  else some (x * ((2 ^ k.toNat : Nat) : Int))

theorem fdiv_two_pow (x : Int) (n : Nat) : x.fdiv ((2 : Int) ^ n) = x >>> n := by
  rw [Int.shiftRight_eq_div_pow]
  have h : (0 : Int) ≤ (2 : Int) ^ n := Int.pow_nonneg (by decide)
  exact Int.fdiv_eq_ediv_of_nonneg x h

theorem shift_sound {x k v : Int} (h : shift x k = some v) : v = erlangShiftLeft x k := by
  unfold shift at h
  unfold erlangShiftLeft
  by_cases hk : k < 0
  · have hk' : ¬ (0 ≤ k) := by omega
    simp only [hk, hk', ↓reduceIte, Option.some.injEq] at h ⊢
    rw [fdiv_two_pow, h]
  · have hk' : 0 ≤ k := by omega
    simp only [hk, hk', ↓reduceIte] at h ⊢
    by_cases hx : x = 0
    · subst hx
      simp at h
      subst h
      simp
    · by_cases hb : k > 2097152
      · simp [hx, hb] at h
      · simp only [hx, hb, ↓reduceIte, Option.some.injEq] at h
        rw [← h, Int.natCast_pow]
        rfl

/-- The `BifCallResult` value: `some v`, or `none` for a shift `shift` does not compute. -/
def bitwise (op : String) (args : List Int) : Option (Option Int) :=
  match op, args with
  | "band", [x, y] => some (some (intLand x y))
  | "bor", [x, y] => some (some (intLor x y))
  | "bxor", [x, y] => some (some (intXor x y))
  | "bnot", [x] => some (some (intBnot x))
  | "bsl", [x, k] => some (shift x k)
  | "bsr", [x, k] => some (shift x (-k))
  | _, _ => none

/-- `badarith`, spelt plainly or as `A<hex>`. -/
def isBadarith (r : String) : Bool := r == "badarith" || r == "A6261646172697468"

/-- An integer operand or result, `I`-prefixed or plain. -/
def parseInt? (w : String) : Option Int := (w.dropWhile (· == 'I')).toInt?

/-- The verdict of one input line; `none` for a line that does not parse. -/
def verdict (l : String) : Option String := do
  let (lhsText, rhsText) ← match l.splitOn " | " with
    | [a, b] => some (a, b)
    | _ => none
  let lhs := lhsText.splitOn " "
  let rhs := rhsText.splitOn " "
  let src ← lhs[0]?
  let op ← lhs[1]?
  let isDivRem := op == "div" || op == "rem"
  if src == "N" then
    -- A non-integer operand: the specification raises `badarith`.
    if isDivRem then
      return (match rhs with
        | ["X", "error", r] => if isBadarith r then s!"AGREE {op} badarith" else s!"MISMATCH {l}"
        | _ => s!"MISMATCH {l}")
    return s!"UNCONSTRAINED {op} error (non-integer)"
  let args ← (lhs.drop 2).mapM parseInt?
  if isDivRem then
    match args with
    | [x, y] =>
      return (match specDivRem op x y, rhs with
        | some (.ok v), ["V", w] => if parseInt? w == some v then s!"AGREE {op}" else s!"MISMATCH {l} lean={v}"
        | some (.error a), ["X", "error", r] =>
          if a == atomBadarith && isBadarith r then s!"AGREE {op} badarith" else s!"MISMATCH {l}"
        | _, _ => s!"MISMATCH {l}")
    | _ => return s!"UNKNOWN {l}"
  match rhs with
  | ["V", w] =>
    return (match bitwise op args with
      | some (some v) => if parseInt? w == some v then s!"AGREE {op}" else s!"MISMATCH {l} lean={v}"
      | some none => s!"NOT-EVALUATED {op} (left shift of a non-zero operand by more than 2^21 bits)"
      | none => s!"UNKNOWN {l}")
  | ["X", c, r] =>
    let r := if r == "A73797374656d5f6c696d6974" then "system_limit" else r
    return s!"UNCONSTRAINED {op} {c}:{r}"
  | _ => return s!"UNKNOWN {l}"

end SpecFuzz.BifCheck

open SpecFuzz.BifCheck in
/-- `lake env lean --run SpecFuzz/BifCheck.lean <check.txt>` (from `proofs/`; input from
`scripts/specfuzz/bifcheck-gen.py`). Prints one count per verdict; exit 1 on a `MISMATCH`,
`UNKNOWN` or `NOT-EVALUATED` verdict, exit 2 on a line that does not parse or on an input with no
`AGREE` verdict. -/
def main (argv : List String) : IO UInt32 := do
  let some path := argv.head?
    | IO.eprintln "usage: BifCheck.lean <check.txt>"; return 2
  let lines ← IO.FS.lines path
  let mut tally : Std.HashMap String Nat := {}
  let mut bad := 0
  let mut agree := 0
  for (l, n) in lines.toList.zip (List.range lines.size) do
    if l.isEmpty || l.startsWith "#" then continue
    let some key := verdict l
      | IO.eprintln s!"{path}:{n + 1}: malformed line: {l}"; return 2
    if key.startsWith "MISMATCH" || key.startsWith "UNKNOWN" || key.startsWith "NOT-EVALUATED" then
      bad := bad + 1
    if key.startsWith "AGREE" then agree := agree + 1
    tally := tally.insert key (tally.getD key 0 + 1)
  for (k, n) in tally.toList.toArray.qsort (fun a b => a.1 < b.1) do
    IO.println s!"{n}\t{k}"
  if agree == 0 then
    IO.eprintln s!"{path}: no AGREE verdict (empty input?)"; return 2
  return (if bad == 0 then 0 else 1)
