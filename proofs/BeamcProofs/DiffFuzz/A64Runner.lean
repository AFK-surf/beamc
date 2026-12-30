/-
Native Lean differential-fuzzing runner for the AArch64 ISA specification
(`lake exe a64_diff_runner [scratch_base_hex]`).

Reads the exact same stdin line format as `tools/diff-fuzz/a64_harness`:
  <id> <save_reg> <code_hex> <x0>..<x30> <sp> <d0>..<d31> <nzcv_hex> <scratch256_hex>
and executes every test case directly through `a64RunExec` (proved sound
against `(a64LTS code).step` in `BeamcProofs.DiffFuzz.A64Step`).
-/
import BeamcProofs.DiffFuzz.A64Step

open Aeneas Aeneas.Std
open BeamcProofs BeamcProofs.Sim BeamcProofs.DiffFuzz

namespace BeamcProofs.DiffFuzz.A64Runner

private def hexDigitVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHexNat (s : String) : Option Nat :=
  s.toList.foldlM (fun acc c => (hexDigitVal c).map fun d => acc * 16 + d) 0

private def parseHexBytesAux : List Char → List UInt8 → Option (List UInt8)
  | [], acc => some acc.reverse
  | a :: b :: rest, acc => do
    let hi ← hexDigitVal a
    let lo ← hexDigitVal b
    parseHexBytesAux rest (UInt8.ofNat (hi * 16 + lo) :: acc)
  | [_], _ => none

private def parseHexBytes (s : String) : Option (List UInt8) :=
  parseHexBytesAux s.toList []

private def hexChars : Array Char :=
  #['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']

private def toHexFixed (n : Nat) (digits : Nat) : String :=
  let rec go : Nat → Nat → List Char → List Char
    | 0, _, acc => acc
    | k + 1, v, acc => go k (v / 16) (hexChars.getD (v % 16) '0' :: acc)
  String.ofList (go digits n [])

private def u8ToStd (b : UInt8) : Std.U8 := ⟨BitVec.ofNat 8 b.toNat⟩

private def nzcvOfWord (w : Nat) : NZCV where
  n := w.testBit 31
  z := w.testBit 30
  c := w.testBit 29
  v := w.testBit 28

private def nzcvToWord (f : NZCV) : Nat :=
  (if f.n then 0x80000000 else 0) +
  (if f.z then 0x40000000 else 0) +
  (if f.c then 0x20000000 else 0) +
  (if f.v then 0x10000000 else 0)

private def runOneLine (scratchBase : BitVec 64) (codeBase : Nat) (line : String) : Option String := do
  let toks := line.trimAscii.toString.splitOn " " |>.filter (fun s => !s.isEmpty)
  if toks.length < 69 then none else
    let arr := toks.toArray
    let idStr := arr[0]!
    -- arr[1] is save_reg (unused by Lean semantics)
    let codeBytes ← parseHexBytes arr[2]!
    let mut regs : Array (BitVec 64) := Array.replicate 64 0#64
    for i in [0:31] do
      let v ← parseHexNat arr[3 + i]!
      regs := regs.set! i (BitVec.ofNat 64 v)
    let spVal ← parseHexNat arr[34]!
    for i in [0:32] do
      let v ← parseHexNat arr[35 + i]!
      regs := regs.set! (32 + i) (BitVec.ofNat 64 v)
    let nzcvWord ← parseHexNat arr[67]!
    let scratchBytes ← parseHexBytes arr[68]!
    if scratchBytes.length ≠ 256 then none else
      let scratchArr : Array (BitVec 8) := (scratchBytes.map fun b => BitVec.ofNat 8 b.toNat).toArray
      let initState : A64St := {
        pc := codeBase
        x := fun idx => regs.getD idx 0#64
        sp := BitVec.ofNat 64 spVal
        nzcv := nzcvOfWord nzcvWord
        mem := fun addr =>
          let off := (addr - scratchBase).toNat
          if off < 256 then scratchArr.getD off 0#8 else 0#8
      }
      let codeStd := codeBytes.map u8ToStd
      let result :=
        if codeBase == 0 then a64RunExec codeStd 256 initState
        else a64NativeRunExec codeStd codeBase 256 initState
      match result with
      | none => some s!"STUCK {idStr}"
      | some fin =>
        let mut parts : Array String := #["OK", idStr, toHexFixed fin.pc 16]
        for i in [0:31] do
          parts := parts.push (toHexFixed (fin.x i).toNat 16)
        parts := parts.push (toHexFixed fin.sp.toNat 16)
        for i in [0:32] do
          parts := parts.push (toHexFixed (fin.x (32 + i)).toNat 16)
        parts := parts.push (toHexFixed (nzcvToWord fin.nzcv) 8)
        let mut scratchOut : List Char := []
        for i in [0:256] do
          let b := (fin.mem (scratchBase + BitVec.ofNat 64 i)).toNat
          scratchOut := hexChars.getD (b % 16) '0' :: hexChars.getD (b / 16) '0' :: scratchOut
        parts := parts.push (String.ofList scratchOut.reverse)
        some (" ".intercalate parts.toList)

end BeamcProofs.DiffFuzz.A64Runner

def BeamcProofs.DiffFuzz.A64Runner.runMain (args : List String) : IO Unit := do
  let scratchBaseNat :=
    match args[0]? with
    | some s => (BeamcProofs.DiffFuzz.A64Runner.parseHexNat s).getD 0x20010000
    | none => 0x20010000
  let codeBaseNat :=
    match args[1]? with
    | some s => (BeamcProofs.DiffFuzz.A64Runner.parseHexNat s).getD 0
    | none => 0
  let scratchBase : BitVec 64 := BitVec.ofNat 64 scratchBaseNat
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let content ← stdin.readToEnd
  for line in content.splitOn "\n" do
    if !line.trimAscii.isEmpty then
      match BeamcProofs.DiffFuzz.A64Runner.runOneLine scratchBase codeBaseNat line with
      | some out => stdout.putStrLn out
      | none => stdout.putStrLn "ERR malformed"
