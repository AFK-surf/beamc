import BeamcProofs.Top.MachEvInst
import BeamcProofs.Sim.F0.CertCheck

/-!
# `MachEvInst`'s tables against P2's linear-checker tables (#1306)

One unpacking: `unpackMfa` is `unpackLinear` (`rfl`, both `matcher.rs:214`).

One thunk table per meaning: `reservedThunk` is the runtime's whole `@native` group (5 thunks),
`thunkOfLinear` the one thunk the linear checker reads (`ApplyMfaPacked`); they agree there, and
every `CertCheck` lemma is generic in `thunkOf`, so `machSim` uses `ProgFits` / `FuncsFit` at
`reservedThunk` (below) with the same premises as `progFits_linear` / `funcsFit_linear`.
-/

namespace BeamcProofs.Top

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.CertCheck

theorem unpackMfa_eq_linear : unpackMfa = unpackLinear := rfl

theorem reservedThunk_of_linear {n : Nat} {k : ThunkKind} (h : thunkOfLinear n = some k) :
    reservedThunk n = some k := by
  unfold thunkOfLinear at h
  split at h
  · cases h; subst_vars; simp [reservedThunk, applyMfaPackedId]
  · split at h
    · cases h; subst_vars; simp [reservedThunk, bifDirectId]
    · cases h

theorem progFits_reserved {prog : Prog} {atoms : List String}
    (hatoms : ∀ i s, atoms[i]? = some s → prog.atomName i = s)
    (hkeys : ∀ key, prog.bifOfKey key = directBifKeyOf atoms key) :
    ProgFits atoms prog reservedThunk unpackMfa :=
  ⟨hatoms, by simp [reservedThunk, applyMfaPackedId], fun _ _ _ _ h => unpackLinear_packed h,
    by simp [reservedThunk, bifDirectId], hkeys⟩

/-- Fewer functions than the first `@native` thunk id (the same bound as `funcsFit_linear`
with `applyMfaPackedId - 1`). -/
theorem funcsFit_reserved {fns : List BeamcCore.Opt.ssa.SsaFunction} (h : fns.length ≤ 2 ^ 32 - 5) :
    FuncsFit fns reservedThunk :=
  ⟨fun n hn => by simp only [reservedThunk]; repeat rw [if_neg (by omega)]⟩

/-- An instance's tables fit the `CertCheck` lemmas. -/
theorem InstanceOf.progFits {target : BeamcCore.Opt.Target} {st : Stages} {img : Image}
    {i : MachEvInst} (hi : InstanceOf target st img i) {atoms : List String}
    (hatoms : ∀ j s, atoms[j]? = some s → i.prog.atomName j = s)
    (hkeys : atoms = st.mach.atom_table.val) :
    ProgFits atoms i.prog i.thunkOf i.unpack := by
  rw [hi.thunkOf, hi.unpack]
  exact progFits_reserved hatoms (fun key => by rw [hi.bifOfKey, hkeys])

end BeamcProofs.Top
