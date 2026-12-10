/-
`lake env lean DiffFuzzMain/F0RunDataCheck.lean`: the values `Top/F0/RunData.lean` and
`RunDataA64.lean` define, elaborated from the generated source, are exactly those a fresh run of
the extracted stages gives (compared through their `ToJson` images). This guards the printer: a
value it dropped or changed would differ here. Outside the kernel; no `native_decide`.
-/
import BeamcProofs.DiffFuzz.F0Stages
import BeamcProofs.Top.F0.RunDataA64

open Lean Meta Aeneas Aeneas.Std
open BeamcProofs.DiffFuzz.F0Stages
open BeamcProofs.Top.F0.RunData

#eval show IO Unit from do
  let path := (← IO.getEnv "F0_BEAM").getD "../tests/fixtures/f0/f0.beam"
  let extra := ((← IO.getEnv "F0_EXTRA").getD "").splitOn "," |>.filter (· ≠ "") |>.map String.toNat!
  let raw ← readRaw path
  match stages .LinuxX86_64 [raw] extra, stages .LinuxAArch64 [raw] extra with
  | .error e, _ | _, .error e => throw (IO.userError s!"STAGE-ERROR {e}")
  | .ok st, .ok a64 =>
    let checks : List (String × Bool) := [
      ("rawF0", toJson rawF0 == toJson [raw]),
      ("witnessF0", toJson witnessF0 == toJson witness),
      ("extraF0", toJson extraF0 == toJson extra.toArray),
      ("stF0", toJson stF0 == toJson st),
      ("stF0A64", toJson stF0A64 == toJson a64)]
    for (n, ok) in checks do
      IO.println s!"ROUNDTRIP {n} {if ok then "ok" else "DIFFERS"}"
    unless checks.all (·.2) do throw (IO.userError "RunData differs from a fresh run")
    IO.println "ROUNDTRIP-OK"
