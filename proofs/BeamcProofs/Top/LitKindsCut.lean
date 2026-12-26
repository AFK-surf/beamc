import BeamcProofs.Top.LitValue
import BeamcProofs.Top.CutCtxOf
import BeamcProofs.CertCheck.LitSlice
import BeamcProofs.Sim.F0.CertBridgeLitKinds
import BeamcProofs.Top.LitAddr
import BeamcProofs.Top.NarrowLiterals

/-!
# The kinds of every literal a `LeaSym` names, on the CUT-SWITCH route

`nativeMachEv_x86_sel` takes `litKinds`, the conclusion of the strict route's `litKinds_of_strict`
(`Top/LitSeesRun.lean`). An accepted `check_function_cut` passed `literal_lea_ok` (`CUT_LITERAL_LEA`),
so every literal's `LeaSym` names a literal of admitted kinds (`CertCheck/LitSlice.lean`).
`litTotal_of_cut`: such a literal has a value, since the narrow check admits only pools that convert.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.General

open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Top
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Top.LitValue (LitKindsCovered)

/-- `check_function_cut` accepting function `fi` passed `literal_lea_ok`. -/
theorem literalLeaOk_of_checkFunctionCut {low : lower_rt.LowProgram} {target : Target}
    {mach : mach.PhysMachProgram} {certs : Slice certfmt.Cert} {sigs : Slice (Std.U32 × Std.U32)}
    {fi : Std.Usize} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.check_function_cut low target mach certs sigs
      fi = ok BeamcCore.CertCheck.opt_verify.VALID)
    (hmf : mach.functions.val[fi.val]? = some mf) :
    BeamcCore.CertCheck.mach_verify.cert.literal_lea_ok low target mf = ok true := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.check_function_cut at h
  obtain ⟨lf, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mf', hmf', h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hi, e⟩ := vidx_ok _ _ _ hmf'
  rw [List.getElem?_eq_getElem hi, ← e] at hmf
  cases hmf
  dsimp only at h
  split at h
  · exact absurd (Result.ok_injective h) CutCtxOf.valid_ne_noCert
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i hbt
    subst hbt
    exact hb
  · exact absurd (Result.ok_injective h) CutCtxOf.valid_ne_literalLea

/-- `litKinds_of_strict`'s conclusion from an accepted `check_program_cut`. -/
theorem litKinds_of_cut {st : Stages} {certs : Slice certfmt.Cert} {fi : Std.Usize}
    (hcut : BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut st.low .LinuxX86_64
      st.mach certs = .ok (fi, BeamcCore.CertCheck.opt_verify.VALID))
    (lowLits : st.low.literals = st.optimized.literals) :
    ∀ (g : Nat) (mf : mach.PhysMachFunction), st.mach.functions.val[g]? = some mf →
      ∀ (k : Nat) (d : Std.U8) (lit : Std.U32),
      mf.ops.val[k]? = some (.LeaSym d (.Literal lit)) →
      LitKindsCovered (loweredProgram st.optimized st.low) lit.val := by
  intro g mf hmf k d lit hop
  obtain ⟨sigs, -, hall⟩ := CutCtxOf.checkFunctionCut_of_checkProgramCut hcut
  obtain ⟨gg, hgg, hc⟩ := hall g (List.getElem?_eq_some_iff.mp hmf).1
  obtain ⟨_, -, ops⟩ :=
    CertCheck.LitSlice.literal_lea_kinds (literalLeaOk_of_checkFunctionCut hc (hgg ▸ hmf))
  apply Sim.F0.LitKinds.litKindsCovered_of_ok
  have e : (alloc.vec.Vec.deref (loweredProgram st.optimized st.low).literals) =
      alloc.vec.Vec.deref st.low.literals := by
    simp [loweredProgram, lowLits]
  rw [e]
  exact (ops k _ hop d lit rfl).2

/-- **Every literal the code names has a value**: it is one of the pool (`lit_kinds`), and every node of a pool the
certified build's narrow check accepts converts (`literalTable_values`). -/
theorem litTotal_of_cut {mode : Std.U64} (cert : certified mode = true) {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (cs : CompileSpec mode raw .LinuxX86_64 witness extra st) {certs : Slice certfmt.Cert} {fi : Std.Usize}
    (hcut : BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut st.low .LinuxX86_64
      st.mach certs = .ok (fi, BeamcCore.CertCheck.opt_verify.VALID))
    (lowLits : st.low.literals = st.optimized.literals)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) {n : Std.U32} (h : LeaLit st n) :
    ∃ v, (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (loweredProgram st.optimized st.low) t).literal n.val =
      some v := by
  obtain ⟨⟨g, mf, k, d, hmf, hop⟩, -⟩ := h
  obtain ⟨sigs, -, hall⟩ := CutCtxOf.checkFunctionCut_of_checkProgramCut hcut
  obtain ⟨gg, hgg, hc⟩ := hall g (List.getElem?_eq_some_iff.mp hmf).1
  obtain ⟨_, -, ops⟩ :=
    CertCheck.LitSlice.literal_lea_kinds (literalLeaOk_of_checkFunctionCut hc (hgg ▸ hmf))
  have lt := Sim.F0.LitKinds.lit_kinds_lt (ops k _ hop d n rfl).2
  have narrow : BeamcCore.Lift.ssa.program.check_narrow st.beam st.core true = ok (.Ok ()) := by
    have h := cs.narrow; rw [cert] at h; exact h
  have hopt : st.optimized = st.core := by
    have h := cs.optimized; unfold OptimizeStep at h; rw [cert] at h
    exact h.2
  have lt' : n.val < (loweredProgram st.optimized st.low).literals.val.length := by
    simpa [alloc.vec.Vec.deref, loweredProgram, lowLits] using lt
  exact BeamcProofs.Opt.Extracted.CoreToFullSsa.literalTable_values
    (p := loweredProgram st.optimized st.low)
    (fun k hk => by
      have r := NarrowLiterals.pool_of_narrow narrow k (by rw [← hopt]; exact hk)
      simpa [loweredProgram, hopt] using r) n.val lt'

end BeamcProofs.Top.General
