import BeamcProofs.Sim.MachEv

/-!
# C19 evaluator: `MachEv.bsmStep` on the probed `bs_match` calls

Reads `Id Op Size Flags NBits Bits` lines (`Bits`: the match state's unread bits as `0`/`1`,
`-` when empty; `c19.py cases`) and prints, for each, what `RowSem.bsMatch` says through
`bsmStep` itself: `Id N` (no behaviour), `Id F` (no match), or `Id V <value> <rest>` with
`<value>` one of `I <int>`, `F <hex64>`, `B <bits>`, `A <atom index>` and `<rest>` the number of
unread bits after the step. Parsing and printing only: every result comes from `bsmStep`.
-/

open BeamcProofs.Sim.MachEv BeamcProofs.Spec

def bitsStr (bs : List Bool) : String :=
  if bs.isEmpty then "-" else String.ofList (bs.map fun b => if b then '1' else '0')

def parseBits (s : String) : List Bool :=
  if s == "-" then [] else s.toList.map (· == '1')

def render : FullVal → String
  | .int n => s!"I {n}"
  | .floatBits b => s!"F {String.ofList ((Nat.toDigits 16 b.toNat))}"
  | .bitstring s => s!"B {bitsStr s.bits}"
  | .atom a => s!"A {a}"
  | _ => "?"

def line (l : String) : String :=
  match l.splitOn " " with
  | [id, op, size, flags, _, bits] =>
    match op.toNat?, size.toNat?, flags.toNat? with
    | some op, some size, some flags =>
      match bsmStep op size flags ⟨parseBits bits⟩ with
      | none => s!"{id} N"
      | some none => s!"{id} F"
      | some (some (v, rest)) => s!"{id} V {render v} {rest.bits.length}"
    | _, _, _ => s!"{id} E"
  | _ => "? E"

def main (args : List String) : IO Unit := do
  let path := args.headD "-"
  let text ← if path == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile path
  for l in text.splitOn "\n" do
    let l := String.ofList (l.toList.filter (· != '\r'))
    if !l.isEmpty then IO.println (line l)
