import BeamcProofs.Top.CutCtxOf
import BeamcProofs.Top.Pipeline

/-!
# The parameter count of a function the CUT build accepts (CUT-NPARAMS; P2)

`check_program_cut` puts a parameter past the argument registers in a `ctx` x-register word
(`CutArgLoc.argLoc`), so a selected function may have more than `|cArgs|` parameters (hello88: 271 of
the 2,499 CUT-accepted functions have 7 or more). What the native hop reads of the count is the bound
`encode_xentry`'s stub and the exports are proved for: `≤ 256` (`CTX_X_MAX_ARGS`), `paramsFit` of
`NativeAssembleX86` and `hparams` of `NativeStubsInstX86.funcEntry_instX86`. The strict check gives it
as `CertBridge.nparams_le_max_of_strict`; this file gives it for the CUT build:

* `nparams_of_loop0`: with no function refused, the selected `nparams` is the entry block's parameter
  count of the source function (`entry_params`);
* `sameCount_of_cut`: so for every function of an accepted `check_program_cut`;
* `cut_nparams`: with `cut_args_fit`, it is at most the argument registers and the 16 `ctx` x registers;
* **`nparams_le_max_of_cut`**, **`nparams_le_max_of_compileSpec`**: at most 256, for an accepted
  `check_program_cut` and for a certified build with CUT-SWITCH on.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.CutNparams

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok)
open BeamcProofs.CertCheck.CutArgLoc (regArgs)
open BeamcProofs.Top.CutCtxOf

/-- The selected function `g` has its source function's parameter count. -/
def SameCount (low : List BeamcCore.Mach.lower_rt.LowFunction)
    (fns : List BeamcCore.Mach.mach.PhysMachFunction) (g : Nat) : Prop :=
  ∃ lf mf, ∃ np : Std.Usize, low[g]? = some lf ∧ fns[g]? = some mf ∧
    certcheck_mach.path_check.entry_params lf.ssa = ok np ∧ mf.nparams.val = np.val

/-- **The first loop of `check_program_cut`**: with no function refused (`bad = n`), every selected
`nparams` is its source function's parameter count. -/
theorem nparams_of_loop0 {low : alloc.vec.Vec BeamcCore.Mach.lower_rt.LowFunction}
    {fns : alloc.vec.Vec BeamcCore.Mach.mach.PhysMachFunction} {n bad : Std.Usize}
    {sigs0 sigs : alloc.vec.Vec (Std.U32 × Std.U32)}
    (h : certcheck_mach.path_check.check_program_cut_loop0 low fns n sigs0 0#usize n = ok (sigs, bad))
    (hbad : ¬ bad < n) : ∀ g < n.val, SameCount low.val fns.val g := by
  unfold certcheck_mach.path_check.check_program_cut_loop0 at h
  have fin := BeamcProofs.Opt.Escape.loop_success _
    (fun x : alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize × Std.Usize =>
      x.2.2.val < n.val ∨ (x.2.2 = n ∧ ∀ g < x.2.1.val, SameCount low.val fns.val g))
    (fun y : alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize =>
      y.2.val < n.val ∨ ∀ g < n.val, SameCount low.val fns.val g)
    ?cont ?done (sigs0, 0#usize, n) (sigs, bad) (.inr ⟨rfl, fun g hg => absurd hg (by simp)⟩) h
  · rcases fin with hb | hs
    · exact absurd hb hbad
    · exact hs
  case done =>
    rintro ⟨s, k, b⟩ y hI hy
    dsimp only at hI hy
    unfold certcheck_mach.path_check.check_program_cut_loop0.body at hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      have e := Result.ok_injective hy
      simp at e
    · rename_i hk
      have hk' : ¬ k.val < n.val := hk
      have e := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at e
      subst e
      rcases hI with hb | ⟨-, hs⟩
      · exact .inl hb
      · exact .inr fun g hg => hs g (by omega)
  case cont =>
    rintro ⟨s, k, b⟩ x' hI hy
    dsimp only at hI hy
    unfold certcheck_mach.path_check.check_program_cut_loop0.body at hy
    split at hy
    swap
    · have e := Result.ok_injective hy
      simp at e
    rename_i hk
    have hk' : k.val < n.val := hk
    obtain ⟨lf, hlf, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨np, hnp, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨b1, hb1, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨s1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨k1, hk1, hy⟩ := (bind_eq_ok _ _ _).mp hy
    have ek : k1.val = k.val + 1 := add1_ok _ _ hk1
    have e := Result.ok_injective hy
    simp only [ControlFlow.cont.injEq] at e
    subst e
    show b1.val < n.val ∨ (b1 = n ∧ ∀ g < k1.val, SameCount low.val fns.val g)
    rcases hI with hb | ⟨rfl, hs⟩
    · -- already refused: `bad` stays
      have hne : ¬ b = n := fun e => by rw [e] at hb; omega
      rw [if_neg hne] at hb1
      cases Result.ok_injective hb1
      exact .inl hb
    · rw [if_pos rfl] at hb1
      obtain ⟨mf, hmf, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
      obtain ⟨i, hi, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
      have ei : UScalar.cast .Usize mf.nparams = i := Result.ok_injective hi
      split at hb1
      · cases Result.ok_injective hb1
        exact .inl hk'
      · rename_i hne
        cases Result.ok_injective hb1
        refine .inr ⟨rfl, fun g hg => ?_⟩
        rcases Nat.lt_or_ge g k.val with lt | ge
        · exact hs g lt
        · have eg : g = k.val := by omega
          subst eg
          obtain ⟨hl, el⟩ := vidx_ok _ _ _ hlf
          obtain ⟨hm, em⟩ := vidx_ok _ _ _ hmf
          refine ⟨lf, mf, np, by rw [el]; exact List.getElem?_eq_getElem hl,
            by rw [em]; exact List.getElem?_eq_getElem hm, hnp, ?_⟩
          have hi' : i.val = np.val := by simpa using hne
          rw [← hi', ← ei]
          exact (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).symm

/-- **An accepted `check_program_cut` gives every selected function its source function's parameter count.** -/
theorem sameCount_of_cut {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert} {k : Std.Usize}
    (h : certcheck_mach.path_check.check_program_cut low target mach certs =
      ok (k, opt_verify.VALID)) {g : Nat} (hlt : g < mach.functions.val.length) :
    SameCount low.functions.val mach.functions.val g := by
  unfold certcheck_mach.path_check.check_program_cut at h
  try dsimp only at h
  split at h
  · exact absurd (congrArg Prod.snd (Result.ok_injective h)) valid_ne_noSegments
  obtain ⟨⟨sg, bad⟩, hl0, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if bad < alloc.vec.Vec.len mach.functions then _ else _) = _ at h
  split at h
  · exact absurd (congrArg Prod.snd (Result.ok_injective h)) valid_ne_abi
  rename_i hbad
  exact nparams_of_loop0 hl0 hbad g (by simpa [alloc.vec.Vec.len] using hlt)

/-- **An accepted `check_program_cut` bounds every selected function's parameters** by the argument
registers and the `ctx` x registers (`cut_args_fit`). -/
theorem cut_nparams {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert} {k : Std.Usize}
    (h : certcheck_mach.path_check.check_program_cut low target mach certs =
      ok (k, opt_verify.VALID)) :
    ∀ (g : Nat) (fn : BeamcCore.Mach.mach.PhysMachFunction), mach.functions.val[g]? = some fn →
      fn.nparams.val ≤ (regArgs target).length + 16 := by
  intro g fn hg
  have hlt : g < mach.functions.val.length := (List.getElem?_eq_some_iff.mp hg).1
  obtain ⟨sigs, -, hall⟩ := accepts_of_checkProgramCut h
  obtain ⟨d, hd⟩ := hall g hlt
  obtain ⟨lf, mf, np, hlf, hmf, hnp, e⟩ := sameCount_of_cut h hlt
  rw [hg] at hmf
  cases hmf
  rw [hd.lf] at hlf
  cases hlf
  rw [hd.nparams] at hnp
  cases Result.ok_injective hnp
  rw [e]
  exact cut_args_fit_le hd.fit

theorem regArgs_le (target : BeamcCore.Opt.Target) : (regArgs target).length ≤ 8 := by
  cases target <;> simp [regArgs]

/-- **CUT-NPARAMS**: every function of a CUT-accepted program has at most `CTX_X_MAX_ARGS` (256)
parameters, the bound the entry stubs and the exports are proved for (`paramsFit`, `hparams`), as
`CertBridge.nparams_le_max_of_strict` gives it on the strict route. -/
theorem nparams_le_max_of_cut {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert} {k : Std.Usize}
    (h : certcheck_mach.path_check.check_program_cut low target mach certs =
      ok (k, opt_verify.VALID)) :
    ∀ (g : Nat) (fn : BeamcCore.Mach.mach.PhysMachFunction), mach.functions.val[g]? = some fn →
      fn.nparams.val ≤ 256 := by
  intro g fn hg
  have h1 := cut_nparams h g fn hg
  have h2 := regArgs_le target
  omega

/-- The same for a certified build with CUT-SWITCH on (`CompileSpec.cutChecked`): `paramsFit` of the
native hop's assembly on the CUT route. -/
theorem nparams_le_max_of_compileSpec {mode raw target witness extra st}
    (cs : CompileSpec mode raw target witness extra st) (hc : certified mode = true)
    (hs : cutSwitch mode = true) :
    ∀ (g : Nat) (fn : BeamcCore.Mach.mach.PhysMachFunction), st.mach.functions.val[g]? = some fn →
      fn.nparams.val ≤ 256 := by
  obtain ⟨fi, code, h, hv⟩ := cs.cutChecked hc hs
  have e : code = opt_verify.VALID := by
    have e1 : code = BeamcCore.Orch.opt_verify.VALID := by simpa using hv
    rw [e1]
    first
    | rfl
    | (unfold BeamcCore.Orch.opt_verify.VALID opt_verify.VALID <;> rfl)
  subst e
  exact nparams_le_max_of_cut h

end BeamcProofs.Top.CutNparams
