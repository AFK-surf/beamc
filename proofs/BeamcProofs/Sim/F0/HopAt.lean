/-
The F0 hop premises (`HopOk`) for **any** linkage: `hopOkS_at` / `hopOkS_at_a64` state them with
the lowered program `LinkAny.f0LoweredAt L` in place of `LinksWitness.f0Lowered` (`codeS`).

`HopOk` reads its program `code` in two places only: the `FullSsa` rows `code.blocks` of
`Cert.WellFormed` (`FuncCert.WellFormed.loweredInstr` / `loweredTerm`), and, in the `tail_mfa`
row of `RowCert`, `code.exports m f n = .builtin`. So it carries over to a `code'` with the same
`blocks` whose exports are `.builtin` wherever `code`'s are (`HopOk.congr_code`).

`programExt p external` builds `blocks` from `p` alone and fills `exports` from `external` only
for names `p` does not define (`programExt_blocks`, `programExt_exports_builtin`). Under
`f0Link` the names it fills with `.builtin` are the run's imports `f0Imports`
(`erlang:get_module_info/1,2`, atoms 25 / 34); so the transport needs of `L` exactly that these
two are builtins (`linkBuiltins`, the same premise as `Top/F0/SourceWitness.lean:304` of #1191, not yet on main). Without it the
statement is false: the `tail_mfa` rows of the F0 run call them.

`hopOkS_at` only transports `WitnessStF0.hopOkS` / `WitnessStF0A64.hopOkS`; it adds no premise.
-/
import BeamcProofs.Sim.F0.WitnessStF0
import BeamcProofs.Sim.F0.WitnessStF0A64
import BeamcProofs.Top.F0.LinkAny

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.HopAt

open beamc_core BeamcProofs.Spec FullMachine FullSsa BeamcProofs.Top BeamcCore.Opt
open MachEv MachRel BeamcProofs.Sim.F0
open BeamcProofs.Top.F0.RunData (stF0 f0Link f0Imports)
open BeamcProofs.Top.F0.LinksWitness (f0Lowered f0_lowLinks)
open BeamcProofs.Top.F0.LinkAny (f0LoweredAt f0_lowLinks_at)

/-! ## `HopOk` reads `code` only through `blocks` and builtin `exports` -/

section congr

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {p : ssa.SsaProgram}
  {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
  {code code' : FullSsa.Program}

theorem funcCert_wf_congr (hb : code.blocks = code'.blocks) {g : Nat} {fc : FuncCert}
    (h : fc.WellFormed arch prog p funIndex code g) : fc.WellFormed arch prog p funIndex code' g :=
  { h with
    loweredInstr := by rw [← hb]; exact h.loweredInstr
    loweredTerm := by rw [← hb]; exact h.loweredTerm }

theorem cert_wf_congr (hb : code.blocks = code'.blocks) {cert : Cert}
    (h : Cert.WellFormed arch prog p funIndex code cert) : Cert.WellFormed arch prog p funIndex code' cert :=
  fun g fc hg => ⟨(h g fc hg).1, funcCert_wf_congr hb (h g fc hg).2⟩

theorem rowCert_congr
    (he : ∀ m f n, code.exports m f n = .builtin → code'.exports m f n = .builtin)
    {tbl : AbiTable W} {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {g : Nat}
    {fc : FuncCert} {rank : Nat → Nat} {pc : Nat}
    (h : RowCert arch abi prog tbl unpack code g fc rank pc) :
    RowCert arch abi prog tbl unpack code' g fc rank pc := by
  rcases h with h | h | h | h | h | h | ⟨m, f, args, t, r, b, e⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨m, f, args, t, r, b, he _ _ _ e⟩)))))

theorem f0Rows_congr
    (he : ∀ m f n, code.exports m f n = .builtin → code'.exports m f n = .builtin)
    {tbl : AbiTable W} {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {cert : Cert}
    (h : F0Rows arch abi prog tbl unpack code cert) : F0Rows arch abi prog tbl unpack code' cert :=
  fun g fc hg => (h g fc hg).imp fun _ hr pc k hk => rowCert_congr he (hr pc k hk)

/-- **`HopOk` carries over** to a program with the same `blocks` whose exports are builtins
wherever the original's are. -/
theorem HopOk.congr_code {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {cert : Cert}
    (hb : code.blocks = code'.blocks)
    (he : ∀ m f n, code.exports m f n = .builtin → code'.exports m f n = .builtin)
    (h : HopOk W arch abi prog cert p funIndex code thunkOf unpack exportOf) :
    HopOk W arch abi prog cert p funIndex code' thunkOf unpack exportOf :=
  { h with
    certWf := cert_wf_congr hb h.certWf
    rows := f0Rows_congr he h.rows }

end congr

/-! ## `programExt` under two import maps -/

section programExt

open BeamcProofs.Opt.Extracted.CoreToFullSsa

/-- Two results of `programExt` on the same program differ only in the imports: the same
`blocks`, and at each name the same export, or each the import map's own entry. -/
theorem programExt_pair {p : ssa.SsaProgram} {e e' : Exports} {c c' : FullSsa.Program}
    (h : programExt (funIndex := none) p e = some c) (h' : programExt (funIndex := none) p e' = some c') :
    c.blocks = c'.blocks ∧ ∀ m n a, c.exports m n a = c'.exports m n a ∨
      (c.exports m n a = e m n a ∧ c'.exports m n a = e' m n a) := by
  unfold programExt at h h'
  cases hc : ((p.functions.val.map (·.mod_atom.val)).eraseDups.mapM
      (moduleCodeExt p (programLink (funIndex := none) p))) with
  | none => simp [hc] at h
  | some code =>
    simp only [hc] at h h'
    cases h
    cases h'
    refine ⟨rfl, fun m n a => ?_⟩
    cases hid : (programLink (funIndex := none) p).exportId m n a with
    | some id => left; simp only [hid]
    | none => right; simp only [hid, and_self]

/-- `blocks` do not depend on the imports. -/
theorem programExt_blocks {p : ssa.SsaProgram} {e e' : Exports} {c c' : FullSsa.Program}
    (h : programExt (funIndex := none) p e = some c) (h' : programExt (funIndex := none) p e' = some c') : c.blocks = c'.blocks :=
  (programExt_pair h h').1

/-- A builtin export of `programExt p e` is a name `p` does not define, filled from `e`; so it
is a builtin of `programExt p e'` wherever `e'` agrees there. -/
theorem programExt_exports_builtin {p : ssa.SsaProgram} {e e' : Exports}
    {c c' : FullSsa.Program} (h : programExt (funIndex := none) p e = some c) (h' : programExt (funIndex := none) p e' = some c')
    {m n a : Nat} (hb : c.exports m n a = .builtin)
    (hee : e m n a = .builtin → e' m n a = .builtin) : c'.exports m n a = .builtin := by
  rcases (programExt_pair h h').2 m n a with hx | ⟨hx, hx'⟩
  · exact hx ▸ hb
  · rw [hx']; exact hee (hx ▸ hb)

end programExt

/-! ## The F0 run under any linkage -/

/-- The linkage premise: `L` resolves the run's imports `erlang:get_module_info/1,2` (atoms 25 /
34) to builtins (as `Top/F0/SourceWitness.lean:304`, #1191). -/
def LinkBuiltins (L : Frontend.Linkage) : Prop :=
  L.builtin 25 34 1 = true ∧ L.builtin 25 34 2 = true

theorem linkExternal_builtin_f0 {L : Frontend.Linkage} (hl : LinkBuiltins L) {m n a : Nat}
    (h : linkExternal f0Link m n a = .builtin) : linkExternal L m n a = .builtin := by
  unfold linkExternal at h ⊢
  split at h
  · rename_i hm
    have hmem : (m, n, a) ∈ f0Imports := by
      simpa [f0Link, List.contains_iff_mem] using hm
    simp only [f0Imports, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp [hl.1]
    · simp [hl.2]
  · cases h

theorem f0LoweredAt_blocks (L : Frontend.Linkage) : f0Lowered.blocks = (f0LoweredAt L).blocks :=
  programExt_blocks f0_lowLinks (f0_lowLinks_at L)

theorem f0LoweredAt_exports {L : Frontend.Linkage} (hl : LinkBuiltins L) (m n a : Nat)
    (h : f0Lowered.exports m n a = .builtin) : (f0LoweredAt L).exports m n a = .builtin :=
  programExt_exports_builtin f0_lowLinks (f0_lowLinks_at L) h (linkExternal_builtin_f0 hl)

variable {W : Type} {er : BitVec 64} {lits : ConstArea}

/-- **The hop premises of the F0 run (x86-64) under any linkage `L` resolving its imports.** -/
theorem hopOkS_at (L : Frontend.Linkage) (linkBuiltins : LinkBuiltins L)
    (hv : HeapViewWriteOutside) (functional : FullReprFunctional)
    (notNonValue : FullReprNotNonValue) :
    HopOk W Arch.x86 WitnessStF0.abiS (WitnessStF0.progS er lits) WitnessStF0.certS WitnessStF0.pS none
      (f0LoweredAt L) WitnessStF0.thunkOfS WitnessStF0.unpackS WitnessStF0.exportOfS :=
  HopOk.congr_code (f0LoweredAt_blocks L) (f0LoweredAt_exports linkBuiltins)
    (WitnessStF0.hopOkS hv functional notNonValue)

/-- **The same for AArch64.** -/
theorem hopOkS_at_a64 (L : Frontend.Linkage) (linkBuiltins : LinkBuiltins L)
    (hv : HeapViewWriteOutside) (functional : FullReprFunctional)
    (notNonValue : FullReprNotNonValue) :
    HopOk W Arch.a64 WitnessStF0A64.abiS (WitnessStF0A64.progS er lits) WitnessStF0A64.certS
      WitnessStF0A64.pS none (f0LoweredAt L) WitnessStF0A64.thunkOfS WitnessStF0A64.unpackS
      WitnessStF0A64.exportOfS :=
  HopOk.congr_code (f0LoweredAt_blocks L) (f0LoweredAt_exports linkBuiltins)
    (WitnessStF0A64.hopOkS hv functional notNonValue)

end BeamcProofs.Sim.F0.HopAt
