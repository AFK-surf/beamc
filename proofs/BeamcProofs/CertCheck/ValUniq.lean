import BeamcProofs.CertCheck.AddSound

/-!
# One node per source value (`ValUniq`; B3, ALIVE-LIVE)

No two nodes of the arena are `Val k` for one `k`. Hash-consing gives it for every arena `intern`
built, but nothing proves that `intern`'s probe finds an existing node; `val_keys_distinct`
(`arena_facts_ok`) checks it on the final arena of a `check_mach` run, and it holds of every prefix
(`ValUniq.of_prefix`). Until the re-extraction with that check it is a named premise beside `Facts`.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.CertCheck.Walk

/-- **One node per source value.** -/
def ValUniq (ar : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  ∀ (i j : Nat) (k : Std.U32), ar.nodes.val[i]? = some (.Val k) → ar.nodes.val[j]? = some (.Val k) → i = j

/-- It holds of every earlier arena (the arena only appends). -/
theorem ValUniq.of_prefix {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (pre : ar.nodes.val <+: ar'.nodes.val) (h : ValUniq ar') : ValUniq ar :=
  fun i j k hi hj => h i j k (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hi)
    (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hj)

end BeamcProofs.CertCheck.Walk
