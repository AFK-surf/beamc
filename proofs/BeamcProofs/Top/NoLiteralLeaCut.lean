/-
# No literal address on the CUT-SWITCH route (CUT-NO-LITERAL-LEA)

A literal's `LeaSym` (`X86Pc32` data relocation, ISA-DATA-RELOC) is not run by the x86-64 op facts
(`Top/NativeLeaSymX86.lean`); their assembly (`Top/NativeLeaSymInstX86.lean`, `hnolit`) takes as a
premise that no selected function has one. On the strict route reason 69 (`no_literal_lea`,
`noLiteralLea_of_strict`) gives it. On the CUT-SWITCH route `check_function_cut` runs the same
check first (`CUT_LITERAL_LEA`), so `CompileSpec.cutChecked` gives it too
(`noLiteralLea_of_cut`). `noLiteralLea_of_compileSpec` is the premise for any certified build.
-/
import BeamcProofs.Sim.F0.CertBridgeAssemble
import BeamcProofs.Top.Pipeline

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.NoLiteralLeaCut

open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Top
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok)


/-- Induction over an Aeneas `loop` on a measure: an invariant `I` kept by every `cont` step
(which lowers `μ`) and turned into `Q` by the `done` step. -/
private theorem loop_ind {α β} (body : α → Result (ControlFlow α β)) (μ : α → Nat) (I : α → Prop)
    (Q : β → Prop)
    (hstep : ∀ x, I x → (∀ y, body x = ok (done y) → Q y) ∧
      (∀ x', body x = ok (cont x') → I x' ∧ μ x' < μ x)) :
    ∀ x y, I x → loop body x = ok y → Q y := by
  intro x
  induction h : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro y hx hl
    rw [loop.eq_1] at hl
    rw [bind_eq_ok] at hl
    obtain ⟨r, hr, hl⟩ := hl
    cases r with
    | done z => simp at hl; subst hl; exact (hstep x hx).1 z hr
    | cont x' =>
      simp only at hl
      obtain ⟨hi, hμ⟩ := (hstep x hx).2 x' hr
      exact ih (μ x') (h ▸ hμ) x' rfl y hi hl

/-- `no_literal_lea` (CertCheck slice) accepting: no op takes a literal's address. -/
theorem no_literal_lea_true {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (h : BeamcCore.CertCheck.mach_verify.cert.no_literal_lea mf = .ok true) :
    ∀ j (hj : j < mf.ops.val.length) d l, mf.ops.val[j] ≠ .LeaSym d (.Literal l) := by
  unfold BeamcCore.CertCheck.mach_verify.cert.no_literal_lea
    BeamcCore.CertCheck.mach_verify.cert.no_literal_lea_loop at h
  refine loop_ind _ (fun x => mf.ops.val.length - x.2.val)
    (fun x => x.1 = true → ∀ j (hj : j < mf.ops.val.length), j < x.2.val →
      ∀ d l, mf.ops.val[j] ≠ .LeaSym d (.Literal l))
    (fun y => y = true → ∀ j (hj : j < mf.ops.val.length) d l, mf.ops.val[j] ≠ .LeaSym d (.Literal l))
    ?_ (true, 0#usize) true (fun _ j _ hj => absurd hj (by simp)) h rfl
  rintro ⟨ok1, k⟩ hI
  dsimp only at hI ⊢
  constructor
  · intro y hy
    unfold BeamcCore.CertCheck.mach_verify.cert.no_literal_lea_loop.body at hy
    dsimp only at hy
    split at hy
    · split at hy
      · obtain ⟨mo, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨b, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨ok2, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨k1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        simp at hy
      · rename_i hok hk
        have hk' : ¬ k.val < mf.ops.val.length := by simpa [alloc.vec.Vec.len] using hk
        cases Result.ok_injective hy
        intro hy1 j hj d l
        exact hI hy1 j hj (by omega) d l
    · rename_i hok
      cases Result.ok_injective hy
      intro hy1; simp_all
  · intro x' hx'
    unfold BeamcCore.CertCheck.mach_verify.cert.no_literal_lea_loop.body at hx'
    dsimp only at hx'
    split at hx'
    · rename_i hok
      split at hx'
      · rename_i hk
        have hk' : k.val < mf.ops.val.length := by simpa [alloc.vec.Vec.len] using hk
        obtain ⟨mo, hmo, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨_, hmo'⟩ := vidx_ok _ _ _ hmo
        obtain ⟨b, hb, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨ok2, hok2, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨k1, hk1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        have hk1v := add1_ok _ _ hk1
        have e := Result.ok_injective hx'
        simp only [ControlFlow.cont.injEq] at e
        subst e
        refine ⟨fun h2 j hj hjk d l => ?_, by dsimp only; omega⟩
        dsimp only at h2 hjk
        have hbf : b = false := by
          cases b
          · rfl
          · subst h2; simp at hok2
        subst hbf
        have h1 : ok1 = true := by subst h2; cases ok1 <;> simp_all
        rcases Nat.lt_or_ge j k.val with lt | ge
        · exact hI h1 j hj lt d l
        · have e2 : j = k.val := by omega
          subst e2
          intro hlit
          rw [hmo', hlit] at hb
          cases Result.ok_injective hb
      · simp at hx'
    · simp at hx'

/-- `check_function_cut` accepting function `fi`: no op of `mach.functions[fi]` takes a literal's
address (`CUT_LITERAL_LEA` is checked first). -/
theorem check_function_cut_noLit {low : lower_rt.LowProgram} {target : Target}
    {mach : mach.PhysMachProgram} {certs : Slice certfmt.Cert} {sigs : Slice (Std.U32 × Std.U32)}
    {fi : Std.Usize} (h : BeamcCore.CertCheck.certcheck_mach.path_check.check_function_cut low target mach certs sigs fi = ok BeamcCore.CertCheck.opt_verify.VALID) :
    ∀ f, mach.functions.val[fi.val]? = some f →
      ∀ (k : Nat) d l, f.ops.val[k]? ≠ some (.LeaSym d (.Literal l)) := by
  intro f hf
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.check_function_cut at h
  obtain ⟨lf, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mf, hmf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hi, e⟩ := vidx_ok _ _ _ hmf
  rw [List.getElem?_eq_getElem hi, ← e] at hf
  cases hf
  dsimp only at h
  split at h
  · have := Result.ok_injective h
    exact absurd this (by
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.CUT_NO_CERT
        BeamcCore.CertCheck.opt_verify.VALID
      decide)
  · obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i hbt
      subst hbt
      have all := no_literal_lea_true hb
      intro k d l hk
      obtain ⟨hkl, e⟩ := List.getElem?_eq_some_iff.mp hk
      exact all k hkl d l e
    · have := Result.ok_injective h
      exact absurd this (by
        unfold BeamcCore.CertCheck.certcheck_mach.path_check.CUT_LITERAL_LEA
          BeamcCore.CertCheck.opt_verify.VALID
        decide)

/-- `check_program_cut`'s second loop accepting: every function below `n` is accepted by
`check_function_cut`. -/
theorem loop1_valid {low : lower_rt.LowProgram} {target : Target}
    {mach : mach.PhysMachProgram} {certs : Slice certfmt.Cert} {n : Std.Usize}
    {sigs : alloc.vec.Vec (Std.U32 × Std.U32)} {r : Std.Usize × Std.U8}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut_loop1 low.atom_table
      low.functions low.exports low.literals low.on_load low.records target mach.atom_table
      mach.functions mach.exports mach.literals mach.on_load mach.records certs n sigs 0#usize
      BeamcCore.CertCheck.opt_verify.VALID = ok r)
    (hr : r.2 = BeamcCore.CertCheck.opt_verify.VALID) :
    ∀ j, j < n.val → ∃ jj : Std.Usize, jj.val = j ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.check_function_cut low target mach certs
        (alloc.vec.Vec.deref sigs) jj = ok BeamcCore.CertCheck.opt_verify.VALID := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut_loop1 at h
  refine loop_ind _
    (fun x => 2 * (n.val - x.1.val) + (if x.2 = BeamcCore.CertCheck.opt_verify.VALID then 1 else 0))
    (fun x => x.2 = BeamcCore.CertCheck.opt_verify.VALID → ∀ j, j < x.1.val → ∃ jj : Std.Usize,
      jj.val = j ∧ BeamcCore.CertCheck.certcheck_mach.path_check.check_function_cut low target mach
        certs (alloc.vec.Vec.deref sigs) jj = ok BeamcCore.CertCheck.opt_verify.VALID)
    (fun y => y.2 = BeamcCore.CertCheck.opt_verify.VALID → ∀ j, j < n.val → ∃ jj : Std.Usize,
      jj.val = j ∧ BeamcCore.CertCheck.certcheck_mach.path_check.check_function_cut low target mach
        certs (alloc.vec.Vec.deref sigs) jj = ok BeamcCore.CertCheck.opt_verify.VALID)
    ?_ (0#usize, BeamcCore.CertCheck.opt_verify.VALID) r
    (fun _ j hj => absurd hj (by simp)) h hr
  rintro ⟨fi, code⟩ hI
  dsimp only at hI ⊢
  constructor
  · intro y hy
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut_loop1.body at hy
    dsimp only at hy
    split at hy
    · rename_i hk
      split at hy
      · obtain ⟨code1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        split at hy
        · obtain ⟨fi1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          simp at hy
        · simp at hy
      · rename_i hv
        cases Result.ok_injective hy
        intro hv2; exact absurd hv2 hv
    · rename_i hk
      have hk' : ¬ fi.val < n.val := hk
      cases Result.ok_injective hy
      intro hv j hj
      exact hI hv j (by omega)
  · intro x' hx'
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut_loop1.body at hx'
    dsimp only at hx'
    split at hx'
    · rename_i hk
      have hk' : fi.val < n.val := hk
      split at hx'
      · rename_i hv
        obtain ⟨code1, hc1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        split at hx'
        · rename_i hv1
          obtain ⟨fi1, hfi1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          have hfi1v := add1_ok _ _ hfi1
          have e := Result.ok_injective hx'
          simp only [ControlFlow.cont.injEq] at e
          subst e
          refine ⟨fun _ j hj => ?_, by dsimp only; rw [if_pos hv1, if_pos hv]; omega⟩
          have hj' : j < fi1.val := hj
          rcases Nat.lt_or_ge j fi.val with lt | ge
          · exact hI hv j lt
          · have e2 : j = fi.val := by omega
            subst e2
            rw [hv1] at hc1
            exact ⟨fi, rfl, hc1⟩
        · rename_i hv1
          have e := Result.ok_injective hx'
          simp only [ControlFlow.cont.injEq] at e
          subst e
          refine ⟨fun h2 => absurd h2 hv1, by dsimp only; rw [if_neg hv1, if_pos hv]; omega⟩
      · simp at hx'
    · simp at hx'

/-- **No literal address on Route B** (CUT-NO-LITERAL-LEA): `check_program_cut` accepting the
selected program means no op of any of its functions takes a literal-pool address. -/
theorem noLiteralLea_of_cut {low : lower_rt.LowProgram} {target : Target}
    {mach : mach.PhysMachProgram} {certs : Slice certfmt.Cert} {fi : Std.Usize} {code : Std.U8}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut low target mach certs =
      ok (fi, code)) (hv : code = BeamcCore.CertCheck.opt_verify.VALID) :
    ∀ (g : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction), mach.functions.val[g]? = some f →
      ∀ (k : Nat) d l, f.ops.val[k]? ≠ some (.LeaSym d (.Literal l)) := by
  intro g f hf
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    exact absurd hv (by
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.CUT_NO_SEGMENTS
        BeamcCore.CertCheck.opt_verify.VALID
      decide)
  · obtain ⟨⟨sigs, bad⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if bad < mach.functions.len then
        ok (bad, BeamcCore.CertCheck.certcheck_mach.path_check.CUT_ABI)
      else
        BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut_loop1 low.atom_table
          low.functions low.exports low.literals low.on_load low.records target mach.atom_table
          mach.functions mach.exports mach.literals mach.on_load mach.records certs mach.functions.len
          sigs 0#usize BeamcCore.CertCheck.opt_verify.VALID) = ok (fi, code) at h
    split at h
    · -- R2c-b's ABI pre-check refused (`CUT_ABI`), not this `VALID`
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact absurd hv (by
        unfold BeamcCore.CertCheck.certcheck_mach.path_check.CUT_ABI
          BeamcCore.CertCheck.opt_verify.VALID
        decide)
    have hg : g < mach.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
    obtain ⟨jj, hjj, hc⟩ := loop1_valid (low := low) (target := target) (mach := mach)
      (certs := certs) (r := (fi, code)) h hv g (by simpa [alloc.vec.Vec.len] using hg)
    subst hjj
    exact check_function_cut_noLit hc f hf

/-- **No literal address in a certified build** (`hnolit` of `Top/NativeLeaSymInstX86.lean`): the
strict route's reason 69 (`noLiteralLea_of_strict`) or, CUT-SWITCH on, Route B's
`CUT_LITERAL_LEA` (`noLiteralLea_of_cut`). -/
theorem noLiteralLea_of_compileSpec {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true) :
    ∀ (g : Nat) (f : mach.PhysMachFunction), st.mach.functions.val[g]? = some f →
      ∀ (k : Nat) d l, f.ops.val[k]? ≠ some (.LeaSym d (.Literal l)) := by
  cases hs : cutSwitch mode
  · obtain ⟨mc, -, strict⟩ := compiled.strictChecked cert hs
    exact BeamcProofs.Sim.F0.CertBridge.noLiteralLea_of_strict strict
  · obtain ⟨fi, code, h, hv⟩ := compiled.cutChecked cert hs
    refine noLiteralLea_of_cut h ?_
    revert hv
    unfold BeamcCore.Orch.opt_verify.VALID BeamcCore.CertCheck.opt_verify.VALID
    simp

end BeamcProofs.Top.NoLiteralLeaCut
