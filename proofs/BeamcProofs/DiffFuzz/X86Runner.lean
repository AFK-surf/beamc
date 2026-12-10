/-
Native Lean differential-fuzzing runner for the x86-64 ISA specification
(`lake exe x86_diff_runner [scratch_base_hex]`).

Reads the exact same stdin line format as `tools/diff-fuzz/x86_harness`:
  <id> <code_hex> <gpr0>..<gpr15> <xmm0>..<xmm15> <rflags_hex> <scratch256_hex>
and executes every test case directly through `x86RunExec` (proved sound
against `(x86LTS code).step` in `BeamcProofs.DiffFuzz.X86Step`).
-/
import BeamcProofs.DiffFuzz.X86Step

open Aeneas Aeneas.Std
open BeamcProofs BeamcProofs.Sim BeamcProofs.DiffFuzz

namespace BeamcProofs.DiffFuzz.X86Runner

private def hexDigitVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def parseHexNat (s : String) : Option Nat :=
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

private def flagsOfMask (mask : Nat) : X86Flags where
  cf := some (mask.testBit 0)
  parity := some (mask.testBit 2)
  zf := some (mask.testBit 6)
  sf := some (mask.testBit 7)
  overflow := some (mask.testBit 11)

private def flagsToMask (f : X86Flags) : Nat :=
  (if f.cf.getD false then 0x001 else 0) +
  (if f.parity.getD false then 0x004 else 0) +
  (if f.zf.getD false then 0x040 else 0) +
  (if f.sf.getD false then 0x080 else 0) +
  (if f.overflow.getD false then 0x800 else 0)

private def flagsDefinedMask (f : X86Flags) : Nat :=
  0x001 +
  (if f.parity.isSome then 0x004 else 0) +
  (if f.zf.isSome then 0x040 else 0) +
  (if f.sf.isSome then 0x080 else 0) +
  (if f.overflow.isSome then 0x800 else 0)

private def runOneLine (scratchBase : BitVec 64) (line : String) : Option String := do
  let toks := line.trimAscii.toString.splitOn " " |>.filter (fun s => !s.isEmpty)
  if toks.length < 36 then none else
    let arr := toks.toArray
    let idStr := arr[0]!
    let codeBytes ← parseHexBytes arr[1]!
    let mut regs : Array (BitVec 64) := Array.replicate 48 0#64
    for i in [0:16] do
      let v ← parseHexNat arr[2 + i]!
      regs := regs.set! i (BitVec.ofNat 64 v)
    for i in [0:16] do
      let v ← parseHexNat arr[18 + i]!
      regs := regs.set! (32 + i) (BitVec.ofNat 64 v)
    let flagsMask ← parseHexNat arr[34]!
    let scratchBytes ← parseHexBytes arr[35]!
    if scratchBytes.length ≠ 256 then none else
      let scratchArr : Array (BitVec 8) := (scratchBytes.map fun b => BitVec.ofNat 8 b.toNat).toArray
      let initState : X86St := {
        pc := 0
        r := fun idx => regs.getD idx 0#64
        flags := flagsOfMask flagsMask
        mem := fun addr =>
          let off := (addr - scratchBase).toNat
          if off < 256 then scratchArr.getD off 0#8 else 0#8
      }
      let codeStd := codeBytes.map u8ToStd
      match x86RunExec codeStd 256 initState with
      | none => some s!"STUCK {idStr}"
      | some fin =>
        let mut parts : Array String := #["OK", idStr, toHexFixed fin.pc 16]
        for i in [0:16] do
          parts := parts.push (toHexFixed (fin.r i).toNat 16)
        for i in [0:16] do
          parts := parts.push (toHexFixed (fin.r (32 + i)).toNat 16)
        parts := parts.push (toHexFixed (flagsToMask fin.flags) 4)
        parts := parts.push (toHexFixed (flagsDefinedMask fin.flags) 4)
        let mut scratchOut : List Char := []
        for i in [0:256] do
          let b := (fin.mem (scratchBase + BitVec.ofNat 64 i)).toNat
          scratchOut := hexChars.getD (b % 16) '0' :: hexChars.getD (b / 16) '0' :: scratchOut
        parts := parts.push (String.ofList scratchOut.reverse)
        some (" ".intercalate parts.toList)

end BeamcProofs.DiffFuzz.X86Runner

def BeamcProofs.DiffFuzz.X86Runner.runMain (args : List String) : IO Unit := do
  let scratchBaseNat :=
    match args.head? with
    | some s => (BeamcProofs.DiffFuzz.X86Runner.parseHexNat s).getD 0x20010000
    | none => 0x20010000
  let scratchBase : BitVec 64 := BitVec.ofNat 64 scratchBaseNat
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let content ← stdin.readToEnd
  for line in content.splitOn "\n" do
    if !line.trimAscii.isEmpty then
      match BeamcProofs.DiffFuzz.X86Runner.runOneLine scratchBase line with
      | some out => stdout.putStrLn out
      | none => stdout.putStrLn "ERR malformed"
