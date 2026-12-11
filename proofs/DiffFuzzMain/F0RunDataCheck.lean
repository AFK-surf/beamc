/-
`lake env lean DiffFuzzMain/F0RunDataCheck.lean`: the values `Top/F0/RunData.lean` and
`RunDataA64.lean` define, elaborated from the generated source, are exactly those a fresh run of
the extracted stages gives (compared through their `ToJson` images). This guards the printer: a
value it dropped or changed would differ here. Then two cross-checks against the Rust run
(`tests/fixtures/f0/f0-trace.txt`, `F0_TRACE`): the selected program's atom table is the encoded
program's (`ATOMS`), and its functions are the encoded ones (`FUNC`: module, function, arity, in
order). Last, B2's tables of the same certified build (`CompiledData.tablesF0`, the `enc` of
`RunTrace.image`) against the trace, every part `Image.ofCompiled` reads: text (`TEXT`), atoms,
export rows (`FUNC`), whole stack-map rows (`STACKMAP`), reduction sites (`REDS x86`) and relocations
(`RELOC`).
Outside the kernel; no `native_decide`.
-/
import BeamcProofs.DiffFuzz.F0Stages
import BeamcProofs.Top.F0.RunDataA64
import BeamcProofs.Top.F0.CompiledData

open Lean Meta Aeneas Aeneas.Std
open BeamcProofs.DiffFuzz.F0Stages
open BeamcProofs.Top.F0.RunData

/-- `lake env lean --run DiffFuzzMain/F0RunDataCheck.lean` (no `#eval`, as `audit.sh` asks of
runners). -/
def main : IO Unit := do
  let path := (← IO.getEnv "F0_BEAM").getD "../tests/fixtures/f0/f0.beam"
  let trace ← readTrace
  let extra := traceExtra trace
  let raw ← readRaw path
  match stages .LinuxX86_64 [raw] extra, stages .LinuxAArch64 [raw] extra with
  | .error e, _ | _, .error e => throw (IO.userError s!"STAGE-ERROR {e}")
  | .ok st, .ok a64 =>
    let checks : List (String × Bool) := [
      ("rawF0", toJson rawF0 == toJson [raw]),
      ("witnessF0", toJson witnessF0 == toJson witness),
      ("extraF0", toJson extraF0 == toJson extra.toArray),
      ("stF0", toJson stF0 == toJson st),
      ("stF0A64", toJson stF0A64 == toJson a64),
      ("f0Imports", f0Imports == imports st),
      ("planF0", match plan st with | .ok p => toJson planF0 == toJson p | .error _ => false),
      ("f0Link.names", f0Link.names == st.core.atom_table.val)]
    -- Against the Rust run of the same input.
    let checks := checks ++ [
      ("stepsF0", toJson stepsF0 == toJson (traceSteps trace "x86" st.mach.functions.val.length)),
      ("stepsF0A64", toJson stepsF0A64 == toJson (traceSteps trace "a64" a64.mach.functions.val.length)),
      ("funcOffsetsF0", funcOffsetsF0 == traceFuncOffsets trace "x86"),
      ("funcOffsetsF0A64", funcOffsetsF0A64 == traceFuncOffsets trace "a64"),
      ("xretOffF0", some xretOffF0 == (traceXret trace "x86").map (·.1)),
      ("xretOffF0A64", some xretOffF0A64 == (traceXret trace "a64").map (·.1)),
      ("rust STEP covers stF0.mach ops", stepsCover stF0.mach stepsF0),
      ("rust STEP covers stF0A64.mach ops", stepsCover stF0A64.mach stepsF0A64),
      ("no STEP x86 line dropped", traceStepRows trace "x86" == stepsRows stepsF0),
      ("no STEP a64 line dropped", traceStepRows trace "a64" == stepsRows stepsF0A64),
      ("funcOffsetsF0: one per selected function", funcOffsetsF0.length == stF0.mach.functions.val.length),
      ("funcOffsetsF0A64: one per selected function",
        funcOffsetsF0A64.length == stF0A64.mach.functions.val.length)]
    let trace := trace.toArray
    let atoms : List String := match trace.toList.find? (·.startsWith "ATOMS ") with
      | some l => match Json.parse ("[" ++ (l.drop 6).toString ++ "]") >>= fromJson? with
        | .ok (xs : Array String) => xs.toList
        | .error _ => []
      | none => []
    let funcs : List (Nat × Nat × Nat) := trace.toList.filterMap fun l =>
      match (l.splitOn " ") with
      | ["FUNC", m, f, a, _, _, _] => some (m.toNat!, f.toNat!, a.toNat!)
      | _ => none
    let funcOffsets : List Nat := trace.toList.filterMap fun l =>
      match (l.splitOn " ") with
      | ["FUNC", _, _, _, off, _, _] => some off.toNat!
      | _ => none
    let selected := stF0.mach.functions.val.map fun f => (f.mod_atom.val, f.fun_atom.val, f.arity.val)
    let checks := checks ++ [
      ("rust ATOMS = stF0.mach.atom_table", !atoms.isEmpty && atoms == stF0.mach.atom_table.val),
      ("rust FUNC = stF0.mach.functions", !funcs.isEmpty && funcs == selected),
      ("funcOffsetsF0 = FUNC text_offset", funcOffsetsF0 == funcOffsets)]
    -- B2's tables of the same build (`CompiledData`) against the trace: one build, two exports.
    let text : List Nat := match trace.toList.find? (·.startsWith "TEXT ") with
      | some l => ((l.drop 5).toString.splitOn ",").map String.toNat!
      | none => []
    let funcRows : List (Nat × Nat × Nat × Nat) := trace.toList.filterMap fun l =>
      match (l.splitOn " ") with
      | ["FUNC", m, f, a, _, _, x] => some (m.toNat!, f.toNat!, a.toNat!, x.toNat!)
      | _ => none
    -- Whole rows, as Rust's `Debug` prints them: `pc_offset`, `frame_size` and every root.
    let stackRows : List String := trace.toList.filterMap fun l =>
      if l.startsWith "STACKMAP " then some (l.drop 9).toString else none
    let reds : Option (List (Nat × Nat)) := match trace.toList.find? (·.startsWith "REDS x86 ") with
      | some l => some (((l.drop 9).toString.splitOn ",").filter (· ≠ "") |>.map fun p =>
          match p.splitOn ":" with
          | [a, c] => (a.toNat!, c.toNat!)
          | _ => (0, 0))
      | none => none
    let relocRows : List String := trace.toList.filterMap fun l =>
      if l.startsWith "RELOC " then some (l.drop 6).toString else none
    let t := BeamcProofs.Top.F0.CompiledData.tablesF0
    let checks := checks ++ [
      ("CompiledData.tablesF0.text = rust TEXT", !text.isEmpty && t.text.map (·.val) == text),
      ("CompiledData.tablesF0.atoms = stF0.mach.atom_table", t.atoms == some stF0.mach.atom_table.val),
      ("CompiledData.tablesF0.exports = rust FUNC (module, function, arity, xentry)",
        t.exports == some funcRows),
      ("CompiledData.tablesF0.stackMaps = rust STACKMAP rows (pc, frame size, roots)",
        !stackRows.isEmpty && t.stackMaps.map stackMapDebug == stackRows),
      ("CompiledData.tablesF0.redsSites = rust REDS x86", reds.isSome && t.redsSites == reds),
      ("CompiledData.tablesF0.relocs = rust RELOC rows", !relocRows.isEmpty && t.relocs.map relocDebug == relocRows)]
    for (n, ok) in checks do
      IO.println s!"ROUNDTRIP {n} {if ok then "ok" else "DIFFERS"}"
    unless checks.all (·.2) do throw (IO.userError "RunData differs from a fresh run")
    IO.println "ROUNDTRIP-OK"
