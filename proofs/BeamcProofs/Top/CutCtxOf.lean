import BeamcProofs.RouteB.Checker.CutBootEntry
import BeamcProofs.RouteB.Checker.CutPathsOf
import BeamcProofs.CertCheck.BootAccept
import BeamcProofs.Top.MachSimNarrow
import BeamcProofs.RouteB.E2.SigsOf
import BeamcProofs.CertCheck.StructProg
import BeamcProofs.CertCheck.TypedOpsOk
import BeamcProofs.RouteB.Checker.LitLeaves

/-!
# One checked function of a CUT build as a `CutCtx` (BOOT-FCLINK, CUT-SELHOP's per-function part; G7)

`check_program_cut low target mach certs` (`certcheck_mach.rs`) accepts a program only when
`check_function_cut` accepts every function `g`. On acceptance `check_function_cut` has computed,
for `g`, the data a `CutCtx` carries: the lowered function `lf.ssa`, its certificate `certs[g]`, the
segments `segprod::produce` built, the checker ABI `cut_abi` built for `entry_params lf.ssa`
parameters, and `check_mach_listed` accepted them (with the BIF keys `bif_keys` computes). This file
reads that data off the acceptance and builds `X_g`:

* `CutFnData.Accepts` / `accepts_of_checkProgramCut`: what an accepted `check_program_cut` says
  about function `g` (`checkFunctionCut_accepts`: `check_function_cut` unfolded to the end);
* `cutCtxOf E p t g d`: `X_g`, the function's static data, with the whole-program parts (runtime,
  lowered code, arch, linked program, runtime table, literal addresses: `CutEnv`) fixed by the
  composition, the link the lowered program's (`programLink p t`), the module and base the strict
  route's (`certOf`: `mod_atom`, `baseOf`), the entry list the entry block's parameters (`entryOf`);
* `certCut low p`: the CUT build's whole-program `MachRel.Cert`: the
  function record of each lowered function, its row maps empty (the cut walk relates states through
  `CutContract`, not through `FuncCert` rows);
* **BOOT-FCLINK** (`fcLink_cutCtxOf`): `FcLink X_g fc` for `fc = certCut.funcs g`, by construction;
* the composition's identities of `CutBootEntry.entryAbiCtx_of` (`entryAbiCtx_cutCtxOf`): `X.entry` is
  the entry block's parameters, `cut_abi` ran on `|X.entry|` parameters within `cut_args_fit`, the
  link's literals are the program link's; left as premises: `VerifiedFacts X.f` and `fits` (both
  whole-program facts of the optimizer's checks) and the arch's argument registers (`harch`, the
  instance's `archOf target`, `cArgs_archOf`);
* **CUTS-U32** (`segs_le_cutCtxOf`): an accepted `check_mach_listed` has at most `2 ^ 32` segments,
  so `CheckMachAll.acc_of_checkMach` applies (`acc_cutCtxOf`);
* **PATHS-OF-EXISTS** (`pathsOf_spec`): for every `X`, `PathsOf X (pathsOf X)`. A path of the
  certificate has at most one arm trace per segment (`CutEndLabel.armRun_func`: the trace is a
  function of the arms), so the listed paths are a finite list over the certificate's paths and
  segments.

`loop_ind` and `loop1_valid` are LV's (#1931 `ef3a66273`).

Not here: the whole-program `Checked` instance over calls between functions (CUT-SELHOP, LV), and
the link from `CertifiedRunCut` (#1931) to the acceptance `accepts_of_checkProgramCut` reads.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.CutCtxOf

open BeamcCore.CertCheck
open BeamcProofs.Spec FullMachine
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutBoot
open BeamcProofs.RouteB.Checker.CutPathsOf
open BeamcProofs.CertCheck.ArmsReach (ArmRun)
open BeamcProofs.CertCheck.TgtCover (PathOfCut)
open BeamcProofs.Top.General (entryOf baseOf)

variable {World : Type}

/-! ## `check_program_cut` accepts every function -/

/-- Induction over an Aeneas `loop` on a measure (LV, #1931). -/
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

/-- `check_program_cut`'s second loop accepting: every function below `n` is accepted by
`check_function_cut` (LV, #1931). -/
theorem loop1_valid {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert} {n : Std.Usize}
    {sigs : alloc.vec.Vec (Std.U32 × Std.U32)} {r : Std.Usize × Std.U8}
    (h : certcheck_mach.path_check.check_program_cut_loop1 low.atom_table
      low.functions low.exports low.literals low.on_load low.records target mach.atom_table
      mach.functions mach.exports mach.literals mach.on_load mach.records certs n sigs 0#usize
      opt_verify.VALID = ok r)
    (hr : r.2 = opt_verify.VALID) :
    ∀ j, j < n.val → ∃ jj : Std.Usize, jj.val = j ∧
      certcheck_mach.path_check.check_function_cut low target mach certs
        (alloc.vec.Vec.deref sigs) jj = ok opt_verify.VALID := by
  unfold certcheck_mach.path_check.check_program_cut_loop1 at h
  refine loop_ind _
    (fun x => 2 * (n.val - x.1.val) + (if x.2 = opt_verify.VALID then 1 else 0))
    (fun x => x.2 = opt_verify.VALID → ∀ j, j < x.1.val → ∃ jj : Std.Usize,
      jj.val = j ∧ certcheck_mach.path_check.check_function_cut low target mach
        certs (alloc.vec.Vec.deref sigs) jj = ok opt_verify.VALID)
    (fun y => y.2 = opt_verify.VALID → ∀ j, j < n.val → ∃ jj : Std.Usize,
      jj.val = j ∧ certcheck_mach.path_check.check_function_cut low target mach
        certs (alloc.vec.Vec.deref sigs) jj = ok opt_verify.VALID)
    ?_ (0#usize, opt_verify.VALID) r
    (fun _ j hj => absurd hj (by simp)) h hr
  rintro ⟨fi, code⟩ hI
  dsimp only at hI ⊢
  constructor
  · intro y hy
    unfold certcheck_mach.path_check.check_program_cut_loop1.body at hy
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
    unfold certcheck_mach.path_check.check_program_cut_loop1.body at hx'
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
          refine ⟨fun _ j hj => ?_, ?_⟩
          · dsimp only at hj
            rcases Nat.lt_or_ge j fi.val with lt | ge
            · exact hI hv j lt
            · have hj' : j = fi.val := by omega
              subst hj'
              have hc1' : certcheck_mach.path_check.check_function_cut low target mach certs
                  (alloc.vec.Vec.deref sigs) fi = ok opt_verify.VALID := by
                rw [← hv1]
                cases low; cases mach; exact hc1
              exact ⟨fi, rfl, hc1'⟩
          · dsimp only
            rw [if_pos hv1, if_pos hv]
            omega
        · rename_i hv1
          have e := Result.ok_injective hx'
          simp only [ControlFlow.cont.injEq] at e
          subst e
          refine ⟨fun hv2 => absurd hv2 hv1, ?_⟩
          dsimp only
          rw [if_neg hv1, if_pos hv]
          omega
      · simp at hx'
    · simp at hx'

/-- The refusal codes of `check_function_cut` / `check_program_cut` are not `VALID`. -/
theorem valid_ne_noSegments : certcheck_mach.path_check.CUT_NO_SEGMENTS ≠ opt_verify.VALID := by
  unfold certcheck_mach.path_check.CUT_NO_SEGMENTS opt_verify.VALID; decide

theorem valid_ne_abi : certcheck_mach.path_check.CUT_ABI ≠ opt_verify.VALID := by
  unfold certcheck_mach.path_check.CUT_ABI opt_verify.VALID; decide

theorem valid_ne_noCert : certcheck_mach.path_check.CUT_NO_CERT ≠ opt_verify.VALID := by
  unfold certcheck_mach.path_check.CUT_NO_CERT opt_verify.VALID; decide

theorem valid_ne_literalLea : certcheck_mach.path_check.CUT_LITERAL_LEA ≠ opt_verify.VALID := by
  unfold certcheck_mach.path_check.CUT_LITERAL_LEA opt_verify.VALID; decide

theorem valid_ne_literalUnlinked :
    certcheck_mach.path_check.CUT_LITERAL_UNLINKED ≠ opt_verify.VALID := by
  unfold certcheck_mach.path_check.CUT_LITERAL_UNLINKED opt_verify.VALID; decide

theorem valid_ne_struct : certcheck_mach.path_check.CUT_STRUCT ≠ opt_verify.VALID := by
  unfold certcheck_mach.path_check.CUT_STRUCT opt_verify.VALID; decide

/-- **An accepted `check_program_cut` accepts every function** with one signature table `sigs` (its
first loop's), whose parameter counts are the source functions' own (`SigsOf`, T14-MAKEFUN) and whose result counts
are the selected functions' (`NretsOf`, CUT-NRETS). -/
theorem checkFunctionCut_of_checkProgramCut {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert} {k : Std.Usize}
    (h : certcheck_mach.path_check.check_program_cut low target mach certs =
      ok (k, opt_verify.VALID)) :
    ∃ sigs : Slice (Std.U32 × Std.U32),
      (BeamcProofs.RouteB.E2.SigsOf low.functions.val sigs.val ∧
        BeamcProofs.RouteB.E2.NretsOf mach.functions.val sigs.val) ∧ ∀ g, g < mach.functions.val.length →
      ∃ gg : Std.Usize, gg.val = g ∧
        certcheck_mach.path_check.check_function_cut low target mach certs sigs gg =
          ok opt_verify.VALID := by
  unfold certcheck_mach.path_check.check_program_cut at h
  try dsimp only at h
  split at h
  · exact absurd (congrArg Prod.snd (Result.ok_injective h)) valid_ne_noSegments
  obtain ⟨⟨sigs, bad⟩, hl0, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if bad < alloc.vec.Vec.len mach.functions then _ else _) = _ at h
  split at h
  · exact absurd (congrArg Prod.snd (Result.ok_injective h)) valid_ne_abi
  rename_i hbad
  have hsigs : BeamcProofs.RouteB.E2.SigsOf low.functions.val sigs.val :=
    BeamcProofs.RouteB.E2.sigsOf_loop0 hl0 hbad
  have hnrets : BeamcProofs.RouteB.E2.NretsOf mach.functions.val sigs.val :=
    BeamcProofs.RouteB.E2.nretsOf_loop0 hl0
  have ed : (alloc.vec.Vec.deref sigs).val = sigs.val := by
    show (Slice.from sigs.val sigs.property).val = sigs.val
    rw [Slice.from_val]
  obtain ⟨⟨i1, i2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if (i2 != opt_verify.VALID) = true then _ else _) = _ at h
  split at h
  -- the program header checks (`cut_header`: `CUT_HEADER` / `CUT_EXPORT_ARITY`) refused
  · rename_i hne
    have e : i2 = opt_verify.VALID := congrArg Prod.snd (Result.ok_injective h)
    rw [e] at hne
    simp at hne
  -- the per-function loop, then `cut_calls` (CALL-PROP-CHECK)
  obtain ⟨⟨fi, c⟩, hl1, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if (c != opt_verify.VALID) = true then _ else _) = _ at h
  split at h
  · rename_i hne
    have e : c = opt_verify.VALID := congrArg Prod.snd (Result.ok_injective h)
    rw [e] at hne
    simp at hne
  rename_i hne
  have ec : c = opt_verify.VALID := UScalar.eq_of_val_eq (by simpa using hne)
  refine ⟨alloc.vec.Vec.deref sigs, by rw [ed]; exact ⟨hsigs, hnrets⟩, fun g hg => ?_⟩
  exact loop1_valid (r := (fi, c)) hl1 ec g (by simpa [alloc.vec.Vec.len] using hg)

/-- An accepted `check_program_cut` ends with an accepted `cut_calls` (CALL-PROP-CHECK). -/
theorem cutCalls_of_checkProgramCut {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert} {k : Std.Usize}
    (h : certcheck_mach.path_check.check_program_cut low target mach certs =
      ok (k, opt_verify.VALID)) :
    certcheck_mach.path_check.cut_calls low target mach = ok (k, opt_verify.VALID) := by
  unfold certcheck_mach.path_check.check_program_cut at h
  try dsimp only at h
  split at h
  · exact absurd (congrArg Prod.snd (Result.ok_injective h)) valid_ne_noSegments
  obtain ⟨⟨sigs, bad⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if bad < alloc.vec.Vec.len mach.functions then _ else _) = _ at h
  split at h
  · exact absurd (congrArg Prod.snd (Result.ok_injective h)) valid_ne_abi
  obtain ⟨⟨i1, i2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if (i2 != opt_verify.VALID) = true then _ else _) = _ at h
  split at h
  · rename_i hne
    have e : i2 = opt_verify.VALID := congrArg Prod.snd (Result.ok_injective h)
    rw [e] at hne
    simp at hne
  obtain ⟨⟨fi, c⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if (c != opt_verify.VALID) = true then _ else _) = _ at h
  split at h
  · rename_i hne
    have e : c = opt_verify.VALID := congrArg Prod.snd (Result.ok_injective h)
    rw [e] at hne
    simp at hne
  exact h

/-! ## `check_mach_listed`'s acceptance: the cut count and the BIF keys -/

set_option maxHeartbeats 1000000 in
/-- **CUTS-U32, and the BIF keys**: an accepted `check_mach_listed` has at most `2 ^ 32` cuts, one
segment per cut, and its BIF keys `bif_keys f abi` are computed (`ok`). -/
theorem checkMachListed_meta {f : BeamcCore.Opt.ssa.SsaFunction}
    {vals : Slice BeamcCore.Opt.witness.ValFact} {segs : Slice opt_verify.seg.Segment}
    {cert : BeamcCore.Opt.certfmt.Cert} {abi : certcheck_mach.path_check.Abi}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : certcheck_mach.path_check.check_mach_listed ar f vals segs cert abi =
      ok (opt_verify.VALID, ar')) :
    cert.cut.cuts.val.length ≤ 2 ^ 32 ∧ segs.val.length = cert.cut.cuts.val.length ∧
      ∃ bv, certcheck_mach.path_check.bif_keys f abi = ok bv := by
  unfold certcheck_mach.path_check.check_mach_listed at h
  peel_bind h as nU with hnU
  peel_bind h as mU with hmU
  by_cases hcu : nU > mU
  · rw [if_pos hcu] at h; (ok_inj h; exact absurd h.1 (by unfold certcheck.CC_FORMAT opt_verify.VALID; decide))
  rw [if_neg hcu] at h
  have hlen : cert.cut.cuts.val.length ≤ 2 ^ 32 := by
    have hb : cert.cut.cuts.val.length < 2 ^ 64 := by
      have h1 : cert.cut.cuts.val.length ≤ Usize.max := cert.cut.cuts.property
      have h2 : Usize.max < 2 ^ 64 := by
        rcases System.Platform.numBits_eq with h | h <;>
          simp [Usize.max, UScalarTy.numBits, h, Usize.numBits]
      omega
    have e1 : nU.val = cert.cut.cuts.val.length := by
      rw [← Result.ok_injective hnU]
      first
      | (simp only [UScalar.cast_val_eq, UScalarTy.numBits]; simp; exact Nat.mod_eq_of_lt hb)
      | (simp [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hb)
      | (simp [UScalar.cast_val_eq]; omega)
    have e2 : mU.val = 2 ^ 32 - 1 := by
      rw [← Result.ok_injective hmU]
      first
      | (simp [UScalar.cast_val_eq, core.num.U32.MAX, U32.rMax])
      | (simp [UScalar.cast_val_eq, core.num.U32.MAX]; rfl)
      | (simp [UScalar.cast_val_eq, core.num.U32.MAX]; decide)
      | (unfold core.num.U32.MAX; simp [UScalar.cast_val_eq])
      | (simp [UScalar.cast_val_eq, core.num.U32.MAX, U32.max])
    have : ¬ mU.val < nU.val := hcu
    omega
  refine ⟨hlen, ?_⟩
  change (if (Slice.len vals != alloc.vec.Vec.len f.val_types) = true then _ else _) = _ at h
  by_cases hc : (Slice.len vals != alloc.vec.Vec.len f.val_types) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by unfold certcheck.CC_FORMAT opt_verify.VALID; decide))
  rw [if_neg hc] at h
  change (if (Slice.len segs != alloc.vec.Vec.len cert.cut.cuts) = true then _ else _) = _ at h
  by_cases hc : (Slice.len segs != alloc.vec.Vec.len cert.cut.cuts) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by unfold certcheck.CC_FORMAT opt_verify.VALID; decide))
  rw [if_neg hc] at h
  have hseg : segs.val.length = cert.cut.cuts.val.length := by
    simpa using hc
  refine ⟨hseg, ?_⟩
  change (if (alloc.vec.Vec.len cert.contracts != alloc.vec.Vec.len cert.cut.cuts) = true then _ else _) = _ at h
  by_cases hc : (alloc.vec.Vec.len cert.contracts != alloc.vec.Vec.len cert.cut.cuts) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by unfold certcheck.CC_FORMAT opt_verify.VALID; decide))
  rw [if_neg hc] at h
  change (if (alloc.vec.Vec.len cert.cut_rank != alloc.vec.Vec.len cert.cut.cuts) = true then _ else _) = _ at h
  by_cases hc : (alloc.vec.Vec.len cert.cut_rank != alloc.vec.Vec.len cert.cut.cuts) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by unfold certcheck.CC_FORMAT opt_verify.VALID; decide))
  rw [if_neg hc] at h
  change (if (alloc.vec.Vec.len cert.paths != alloc.vec.Vec.len cert.cut.paths) = true then _ else _) = _ at h
  by_cases hc : (alloc.vec.Vec.len cert.paths != alloc.vec.Vec.len cert.cut.paths) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by unfold certcheck.CC_FORMAT opt_verify.VALID; decide))
  rw [if_neg hc] at h
  peel_bind h as b
  by_cases hc : b = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by unfold certcheck.CC_FORMAT opt_verify.VALID; decide))
  rw [if_neg hc] at h
  change (if (alloc.vec.Vec.len cert.cut.inv != alloc.vec.Vec.len cert.cut.cuts) = true then _ else _) = _ at h
  by_cases hc : (alloc.vec.Vec.len cert.cut.inv != alloc.vec.Vec.len cert.cut.cuts) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by unfold certcheck.CC_FORMAT opt_verify.VALID; decide))
  rw [if_neg hc] at h
  peel_bind h as code with hc0
  by_cases hc : (code != opt_verify.VALID) = true
  · rw [if_pos hc] at h; ok_inj h; simp [h.1] at hc
  rw [if_neg hc] at h
  peel_bind h as entry
  by_cases hc : entry = ssa_sym.sym.NONE
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by unfold certcheck.CC_ENTRY opt_verify.VALID; decide))
  rw [if_neg hc] at h
  peel_bind h
  peel_bind h as ⟨e1, i9⟩
  change (if (i9 != 0#u32) = true then _ else _) = _ at h
  by_cases hc : (i9 != 0#u32) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by unfold certcheck.CC_ENTRY opt_verify.VALID; decide))
  rw [if_neg hc] at h
  peel_bind h
  peel_bind h
  peel_bind h as b1
  change (if b1 = true then _ else _) = _ at h
  by_cases hc : b1 = true
  · rw [if_pos hc] at h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h as bifs0 with hbk
    exact ⟨bifs0, hbk⟩
  · rw [if_neg hc] at h; (ok_inj h; exact absurd h.1 (by unfold certcheck.CC_ENTRY opt_verify.VALID; decide))

/-- `check_mach` accepting is `check_mach_listed` accepting, then `arena_facts_ok` on its last arena (then
`tgt_cover`). -/
theorem checkMachListed_of_checkMach {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {vals : Slice BeamcCore.Opt.witness.ValFact}
    {segs : Slice opt_verify.seg.Segment} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : certcheck_mach.path_check.check_mach ar f vals segs cert abi = ok (opt_verify.VALID, ar')) :
    certcheck_mach.path_check.check_mach_listed ar f vals segs cert abi = ok (opt_verify.VALID, ar') ∧
      certcheck_mach.arena_facts_ok ar' = ok true := by
  unfold certcheck_mach.path_check.check_mach at h
  obtain ⟨⟨code, ar1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if (code != opt_verify.VALID) = true then _ else _) = _ at h
  by_cases hc : (code != opt_verify.VALID) = true
  · rw [if_pos hc] at h; ok_inj h; simp [h.1] at hc
  have hv : code = opt_verify.VALID := by
    first
    | simpa using hc
    | exact UScalar.eq_of_val_eq (by simpa using hc)
  subst hv
  rw [if_neg hc] at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | true =>
    -- each later exit returns the arena `check_mach_listed` ended in
    have e : ar1 = ar' := by
      rw [if_pos rfl] at h
      obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases b1 with
      | false =>
        rw [if_neg (by simp)] at h
        exact congrArg Prod.snd (Result.ok_injective h)
      | true =>
        rw [if_pos rfl] at h
        obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b2 with
        | false =>
          rw [if_neg (by simp)] at h
          exact congrArg Prod.snd (Result.ok_injective h)
        | true =>
          rw [if_pos rfl] at h
          obtain ⟨b3, -, h⟩ := (bind_eq_ok _ _ _).mp h
          cases b3 with
          | false =>
            rw [if_neg (by simp)] at h
            exact congrArg Prod.snd (Result.ok_injective h)
          | true =>
            rw [if_pos rfl] at h
            obtain ⟨b4, -, h⟩ := (bind_eq_ok _ _ _).mp h
            cases b4 with
            | false =>
              rw [if_neg (by simp)] at h
              exact congrArg Prod.snd (Result.ok_injective h)
            | true =>
              rw [if_pos rfl] at h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              exact congrArg Prod.snd (Result.ok_injective h)
    subst e
    exact ⟨hl, hb⟩
  | false =>
    rw [if_neg (by simp)] at h
    ok_inj h
    exact absurd h.1 (by unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)

/-! ## The data `check_function_cut` computed for one function -/

/-- What `check_function_cut` computed for one function when it accepted it. -/
structure CutFnData where
  lf : BeamcCore.Mach.lower_rt.LowFunction
  mf : BeamcCore.Mach.mach.PhysMachFunction
  cert : BeamcCore.Opt.certfmt.Cert
  segs : Slice opt_verify.seg.Segment
  nparams : Std.Usize
  abi : certcheck_mach.path_check.Abi
  bifs : alloc.vec.Vec (Std.U32 × Std.U32 × Std.Usize)
  /-- The value facts it passed to `check_mach`. -/
  vals : Slice BeamcCore.Opt.witness.ValFact
  /-- The arena `produce` ended in, which `check_mach` started from. -/
  arP : BeamcCore.Opt.ssa_sym.sym.Arena
  /-- The arena `check_mach` ended in. -/
  arE : BeamcCore.Opt.ssa_sym.sym.Arena

/-- **`check_function_cut` accepted function `g` with data `d`.** -/
structure CutFnData.Accepts (low : BeamcCore.Mach.lower_rt.LowProgram) (target : BeamcCore.Opt.Target)
    (mach : BeamcCore.Mach.mach.PhysMachProgram) (certs : Slice BeamcCore.Opt.certfmt.Cert) (sigs : Slice (Std.U32 × Std.U32))
    (g : Nat) (d : CutFnData) : Prop where
  lf : low.functions.val[g]? = some d.lf
  mf : mach.functions.val[g]? = some d.mf
  cert : certs.val[g]? = some d.cert
  /-- CUT-STRUCT-UNCHECKED: its structural checks passed. -/
  struct : ∃ fi : Std.Usize, fi.val = g ∧
    mach_verify.cert.check_func_struct low fi target d.mf = ok (.Ok ())
  /-- The producer ran from the empty arena, to `d.arP`. -/
  segs : ∃ ar out, ssa_sym.sym.Arena.new = ok ar ∧
    mach_verify.segprod.produce ar d.mf target (alloc.vec.Vec.len d.lf.ssa.blocks)
      (alloc.vec.Vec.deref d.cert.cut.cuts) sigs (alloc.vec.Vec.deref low.atom_table) = ok (.Ok out, d.arP) ∧
    d.segs = alloc.vec.Vec.deref out.segs ∧
    certcheck_mach.path_check.cut_labels_match (alloc.vec.Vec.deref d.cert.cut.cuts)
      (alloc.vec.Vec.deref out.cut_labels) = ok true
  nparams : certcheck_mach.path_check.entry_params d.lf.ssa = ok d.nparams
  fit : certcheck_mach.path_check.cut_args_fit target d.nparams = ok true
  litTuples_eq : certcheck_mach.path_check.collect_lit_tuples (alloc.vec.Vec.deref low.literals) = ok d.abi.lit_tuples
  abi : certcheck_mach.path_check.cut_abi_lits target (alloc.vec.Vec.deref low.atom_table)
    d.mf.frame_size d.nparams d.mf.saved_csr_mask d.abi.lit_tuples = ok d.abi
  /-- `check_mach` accepted, from `d.arP` to `d.arE` (`check_mach_listed`, then `arena_facts_ok` and
  `tgt_cover`: rule 4's `CutGood`, `TgtCover.tgt_cover_sound`). -/
  checked : certcheck_mach.path_check.check_mach d.arP d.lf.ssa d.vals d.segs d.cert d.abi =
    ok (opt_verify.VALID, d.arE)
  /-- Its first part, `check_mach_listed`, accepted, to the same arena (`checkMachListed_of_checkMach`). -/
  listed : certcheck_mach.path_check.check_mach_listed d.arP d.lf.ssa d.vals d.segs d.cert d.abi =
    ok (opt_verify.VALID, d.arE)
  /-- `arena_facts_ok` accepted that arena. -/
  facts : certcheck_mach.arena_facts_ok d.arE = ok true
  /-- Every literal address in it is one the function's code takes (LITS-IN, `lit_leaves_ok`). -/
  lits : ∃ v, mach_verify.cert.literal_leas d.mf = ok v ∧
    certcheck_mach.lit_leaves_ok d.arE (alloc.vec.Vec.deref v) = ok true
  bifs : certcheck_mach.path_check.bif_keys d.lf.ssa d.abi = ok d.bifs

/-- **`check_function_cut` unfolded**: accepting function `g` gives its data. -/
theorem accepts_of_checkFunctionCut {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert} {sigs : Slice (Std.U32 × Std.U32)}
    {fi : Std.Usize}
    (h : certcheck_mach.path_check.check_function_cut low target mach certs sigs fi =
      ok opt_verify.VALID) :
    ∃ d : CutFnData, d.Accepts low target mach certs sigs fi.val := by
  unfold certcheck_mach.path_check.check_function_cut at h
  obtain ⟨lf, hlf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mf, hmf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hil, el⟩ := vidx_ok _ _ _ hlf
  obtain ⟨him, em⟩ := vidx_ok _ _ _ hmf
  try dsimp only at h
  split at h
  · exact absurd (Result.ok_injective h) valid_ne_noCert
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · exact absurd (Result.ok_injective h) valid_ne_literalLea
  rename_i hbt
  subst hbt
  obtain ⟨rs, hrs, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases rs with u | e
  swap
  · exact absurd (Result.ok_injective h) valid_ne_struct
  try dsimp only at h
  obtain ⟨cert, hcert, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hic, ec⟩ := sidx_ok _ _ _ hcert
  obtain ⟨ar, hnew, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, ar1⟩, hprod, h⟩ := (bind_eq_ok _ _ _).mp h
  change (match r with | core.result.Result.Ok out => _ | core.result.Result.Err _ => _) = _ at h
  rcases r with out | e
  swap
  · exact absurd (Result.ok_injective h) valid_ne_noSegments
  try dsimp only at h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · exact absurd (Result.ok_injective h) valid_ne_noCert
  rename_i hb1t
  subst hb1t
  obtain ⟨nparams, hnp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · exact absurd (Result.ok_injective h) valid_ne_abi
  rename_i hb2t
  subst hb2t
  obtain ⟨lts, hlts, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨abi, habi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨vals, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨i3, ar2⟩, hcm, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if (i3 != opt_verify.VALID) = true then _ else _) = _ at h
  by_cases hc : (i3 != opt_verify.VALID) = true
  · rw [if_pos hc] at h
    have e := Result.ok_injective h
    subst e
    simp at hc
  rw [if_neg hc] at h
  have hi3 : i3 = opt_verify.VALID := UScalar.eq_of_val_eq (by simpa using hc)
  subst hi3
  obtain ⟨leas, hleas, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · exact absurd (Result.ok_injective h) valid_ne_literalUnlinked
  rename_i hb3t
  subst hb3t
  obtain ⟨hl, hfa⟩ := checkMachListed_of_checkMach hcm
  obtain ⟨-, -, bv, hbv⟩ := checkMachListed_meta hl
  refine ⟨⟨lf, mf, cert, alloc.vec.Vec.deref out.segs, nparams, abi, bv,
    alloc.vec.Vec.deref vals, ar1, ar2⟩, ?_⟩
  have habi_lt : abi.lit_tuples = lts := by
    have h0 := habi
    unfold certcheck_mach.path_check.cut_abi_lits at h0
    obtain ⟨_, _, h0⟩ := (bind_eq_ok _ _ _).mp h0
    obtain ⟨_, _, h0⟩ := (bind_eq_ok _ _ _).mp h0
    obtain ⟨_, _, h0⟩ := (bind_eq_ok _ _ _).mp h0
    obtain ⟨_, _, h0⟩ := (bind_eq_ok _ _ _).mp h0
    obtain ⟨_, _, h0⟩ := (bind_eq_ok _ _ _).mp h0
    obtain ⟨_, _, h0⟩ := (bind_eq_ok _ _ _).mp h0
    obtain ⟨_, _, h0⟩ := (bind_eq_ok _ _ _).mp h0
    obtain ⟨_, _, h0⟩ := (bind_eq_ok _ _ _).mp h0
    obtain ⟨_, _, h0⟩ := (bind_eq_ok _ _ _).mp h0
    have e := Result.ok_injective h0
    rw [← e]
  exact {
    lf := by rw [List.getElem?_eq_getElem hil, el]
    mf := by rw [List.getElem?_eq_getElem him, em]
    cert := by rw [List.getElem?_eq_getElem hic, ec]
    struct := ⟨fi, rfl, hrs⟩
    segs := ⟨ar, out, hnew, hprod, rfl, hb1⟩
    nparams := hnp
    fit := hb2
    litTuples_eq := by rw [habi_lt]; exact hlts
    abi := by rw [habi_lt]; exact habi
    checked := hcm
    listed := hl
    facts := hfa
    lits := ⟨leas, hleas, hb3⟩
    bifs := hbv }

/-- **An accepted `check_program_cut` gives every function's data**, and its signature table's
parameter counts are the source functions' own (`SigsOf`), its result counts the selected functions' (`NretsOf`). -/
theorem accepts_of_checkProgramCut {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert} {k : Std.Usize}
    (h : certcheck_mach.path_check.check_program_cut low target mach certs =
      ok (k, opt_verify.VALID)) :
    ∃ sigs : Slice (Std.U32 × Std.U32),
      (BeamcProofs.RouteB.E2.SigsOf low.functions.val sigs.val ∧
        BeamcProofs.RouteB.E2.NretsOf mach.functions.val sigs.val) ∧ ∀ g, g < mach.functions.val.length →
      ∃ d : CutFnData, d.Accepts low target mach certs sigs g := by
  obtain ⟨sigs, hsigs, hall⟩ := checkFunctionCut_of_checkProgramCut h
  refine ⟨sigs, hsigs, fun g hg => ?_⟩
  obtain ⟨gg, rfl, hgg⟩ := hall g hg
  exact accepts_of_checkFunctionCut hgg

/-- **CUT-STRUCT-UNCHECKED on the program**: an accepted `check_program_cut` on x86-64 checked the
structure of every selected function. -/
theorem progStruct_of_cut {low : BeamcCore.Mach.lower_rt.LowProgram}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert} {k : Std.Usize}
    (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach certs =
      ok (k, opt_verify.VALID)) :
    BeamcProofs.CertCheck.StructProg.ProgStruct low mach := by
  obtain ⟨sigs, -, hall⟩ := accepts_of_checkProgramCut h
  intro g hg
  obtain ⟨d, hd⟩ := hall g hg
  obtain ⟨fi, hfi, hs⟩ := hd.struct
  have e : mach.functions.val[g] = d.mf := by
    have := hd.mf
    rw [List.getElem?_eq_getElem hg] at this
    exact Option.some.inj this
  exact ⟨fi, hfi, by rw [e]; exact hs⟩

/-! ## `X_g` and the CUT build's certificate -/

/-- The whole-program parts of a `CutCtx`, the same for every function (the composition's). -/
structure CutEnv (World : Type) where
  runtime : Runtime World
  code : FullSsa.Program
  names : BeamcProofs.Opt.Extracted.CoreToFullSsa.ExtCtx
  arch : BeamcProofs.Sim.MachEv.Arch
  prog : BeamcProofs.Sim.MachEv.Prog
  tbl : BeamcProofs.Sim.MachEv.AbiTable World
  litAddr : Nat → Option (BitVec 64)

/-- **`X_g`**: function `g` of the lowered program `p` (link `programLink p t`), with the data
`check_function_cut` computed for it. -/
noncomputable def cutCtxOf (E : CutEnv World) (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) (g : Nat) (d : CutFnData) :
    CutCtx World where
  runtime := E.runtime
  code := E.code
  names := E.names
  m := d.lf.ssa.mod_atom.val
  base := baseOf p d.lf.ssa
  entry := entryOf d.lf.ssa
  link := BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink p t
  f := d.lf.ssa
  cert := d.cert
  abi := d.abi
  segs := d.segs
  bifs := alloc.vec.Vec.deref d.bifs
  arP := d.arP
  func := g
  arch := E.arch
  prog := E.prog
  tbl := E.tbl
  mabi := BeamcProofs.Sim.F0.AbiWitness.abiReal
  litAddr := E.litAddr

/-- **TAIL-MABI**: `X_g`'s ABI, the one `CutInv.seen` reads the result with, is the run's: both are
`abiReal` (`TailFloat.eff_tail`'s `hab`, at a run `MTrace X_g abiReal`). -/
theorem mabi_cutCtxOf (E : CutEnv World) (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) (g : Nat) (d : CutFnData) :
    (cutCtxOf E p t g d).mabi = BeamcProofs.Sim.F0.AbiWitness.abiReal := rfl

/-- The function record of a lowered function on the CUT build: its module and base as `certOf`
gives them, its entry parameters; no row maps (the cut walk does not read them). -/
noncomputable def cutFuncCert (p : BeamcCore.Opt.ssa.SsaProgram) (f : BeamcCore.Opt.ssa.SsaFunction) :
    BeamcProofs.Sim.MachRel.FuncCert where
  fn := f
  modAtom := f.mod_atom.val
  base := baseOf p f
  entry := entryOf f
  opAt _ := none
  retOpAt _ := none
  loc _ _ := none
  locAcross _ _ := none

/-- **The CUT build's certificate**: function `g`'s record is its lowered function's. -/
noncomputable def certCut (low : BeamcCore.Mach.lower_rt.LowProgram) (p : BeamcCore.Opt.ssa.SsaProgram) :
    BeamcProofs.Sim.MachRel.Cert :=
  ⟨fun g => (low.functions.val[g]?).map fun lf => cutFuncCert p lf.ssa⟩

/-- **BOOT-FCLINK**: the certificate's record of function `g` is `X_g`'s. -/
theorem fcLink_cutCtxOf {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert} {sigs : Slice (Std.U32 × Std.U32)}
    {g : Nat} {d : CutFnData} (hd : d.Accepts low target mach certs sigs g)
    (E : CutEnv World) (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable)
    {fc : BeamcProofs.Sim.MachRel.FuncCert} (hfc : (certCut low p).funcs g = some fc) :
    FcLink (cutCtxOf E p t g d) fc := by
  simp only [certCut, hd.lf, Option.map_some, Option.some.injEq] at hfc
  subst hfc
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Function `g` has a record in the CUT build's certificate. -/
theorem certCut_funcs {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert} {sigs : Slice (Std.U32 × Std.U32)}
    {g : Nat} {d : CutFnData} (hd : d.Accepts low target mach certs sigs g) (p : BeamcCore.Opt.ssa.SsaProgram) :
    (certCut low p).funcs g = some (cutFuncCert p d.lf.ssa) := by
  simp [certCut, hd.lf]

/-! ## The composition's identities of `entryAbiCtx_of` -/

/-- `entry_params` counts the entry list. -/
theorem entryOf_length {f : BeamcCore.Opt.ssa.SsaFunction} {n : Std.Usize}
    (h : certcheck_mach.path_check.entry_params f = ok n) : (entryOf f).length = n.val := by
  unfold certcheck_mach.path_check.entry_params at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [alloc.vec.Vec.is_empty, Result.ok.injEq] at hb
  cases hbl : f.blocks.val with
  | nil =>
    have hb1 : b = true := by
      rw [← hb]
      first
      | simp [alloc.vec.Vec.length, hbl]
      | simp [alloc.vec.Vec.len, hbl]
      | simp [hbl]
    subst hb1
    rw [if_pos rfl] at h
    have hn := Result.ok_injective h
    subst hn
    simp [entryOf, hbl]
  | cons b0 rest =>
    have hb1 : b = false := by
      rw [← hb]
      first
      | simp [alloc.vec.Vec.length, hbl]
      | simp [alloc.vec.Vec.len, hbl]
      | simp [hbl]
    subst hb1
    rw [if_neg Bool.false_ne_true] at h
    obtain ⟨sb, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hi0, esb⟩ := vidx_ok _ _ _ hsb
    have hn := Result.ok_injective h
    subst hn
    simp only [hbl, List.getElem_cons_zero] at esb
    subst esb
    simp [entryOf, hbl, alloc.vec.Vec.len]

/-- `cut_args_fit` accepting bounds the parameters by the argument registers and the `ctx` words. -/
theorem cut_args_fit_le {target : BeamcCore.Opt.Target} {n : Std.Usize}
    (h : certcheck_mach.path_check.cut_args_fit target n = ok true) :
    n.val ≤ (BeamcProofs.CertCheck.CutArgLoc.regArgs target).length + 16 := by
  unfold certcheck_mach.path_check.cut_args_fit at h
  obtain ⟨ri, hri, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hargs := BeamcProofs.CertCheck.CutArgLoc.reg_info_args hri
  have hl : ri.args.val.length = (BeamcProofs.CertCheck.CutArgLoc.regArgs target).length := by
    rw [← hargs, List.length_map]
  have hv : i1.val = ri.args.val.length + 16 := by
    have := UScalar.add_equiv (Slice.len ri.args) abi.CTX_X_REG_COUNT
    rw [hi1] at this
    simp only [abi.CTX_X_REG_COUNT] at this
    simpa [Slice.len] using this.2.1
  have hle : n ≤ i1 := by simpa using Result.ok_injective h
  have : n.val ≤ i1.val := hle
  omega

/-- The `MachEv` arch of a target has that target's argument registers. -/
theorem cArgs_archOf (target : BeamcCore.Opt.Target) :
    (archOf target).cArgs = BeamcProofs.CertCheck.CutArgLoc.regArgs target := by
  cases target <;> rfl

/-- **`EntryAbiCtx` of `X_g`**: `entryAbiCtx_of` with the composition's identities discharged
(`X.entry` the entry block's parameters, `cut_abi` on `|X.entry|` parameters within `cut_args_fit`,
the program link's literals). Left: `VerifiedFacts`, `fits`, the arch's argument registers. -/
theorem entryAbiCtx_cutCtxOf {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert} {sigs : Slice (Std.U32 × Std.U32)}
    {g : Nat} {d : CutFnData} (hd : d.Accepts low target mach certs sigs g)
    (E : CutEnv World) (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable)
    (ver : BeamcProofs.Opt.Preserve.VerifiedFacts d.lf.ssa)
    (fits : BeamcProofs.Opt.FullPassSound.Gvn.instructionCount d.lf.ssa.blocks.val < 2 ^ 32)
    (harch : E.arch.cArgs = BeamcProofs.CertCheck.CutArgLoc.regArgs target)
    (raw : BeamcProofs.SsaSym.Ext.RawFlow d.lf.ssa) :
    CutBoot.EntryAbiCtx (cutCtxOf E p t g d) BeamcProofs.Sim.F0.AbiWitness.abiReal := by
  refine CutBootEntry.entryAbiCtx_of (X := cutCtxOf E p t g d) (p := p) (t := t)
    ver fits ?_ hd.abi ?_ (cut_args_fit_le hd.fit) harch rfl raw
  · intro b0 hb0
    show b0.params.val = entryOf d.lf.ssa
    cases hbl : d.lf.ssa.blocks.val with
    | nil => simp [cutCtxOf, hbl] at hb0
    | cons a rest =>
      simp only [cutCtxOf, hbl, List.head?_cons, Option.some.injEq] at hb0
      subst hb0
      simp [entryOf, hbl]
  · exact entryOf_length hd.nparams

/-! ## CUTS-U32 and `acc_of_checkMach` at `X_g` -/

/-- **CUTS-U32** at `X_g`: at most `2 ^ 32` segments. -/
theorem segs_le_cutCtxOf {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert} {sigs : Slice (Std.U32 × Std.U32)}
    {g : Nat} {d : CutFnData} (hd : d.Accepts low target mach certs sigs g)
    (E : CutEnv World) (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) :
    (cutCtxOf E p t g d).segs.val.length ≤ 2 ^ 32 := by
  obtain ⟨hc, hs, -⟩ := checkMachListed_meta hd.listed
  show d.segs.val.length ≤ 2 ^ 32
  omega

/-- **SRC-TYPED**: the operation nodes of the arena the accepted `check_mach` run ends in are typed
(`typed_ops_ok`). -/
theorem typedRun_of {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert}
    {sigs : Slice (Std.U32 × Std.U32)} {g : Nat} {d : CutFnData}
    (hd : d.Accepts low target mach certs sigs g) :
    BeamcProofs.SsaSym.TypedOps d.lf.ssa (BeamcProofs.SsaSym.Ext.absArena d.arE) :=
  BeamcProofs.CertCheck.TypedOpsOk.typedOps_of_checkMach hd.checked

/-- **LITS-IN of an accepted function**: the arena its accepted `check_mach` run ends in has only literal
addresses `S` holds of, when `S` holds of every literal whose address the code takes (`takes`;
`CutInst.takes_inst`, from `Top/LitAddr.lean`'s `litAddr_isSome`). -/
theorem litsIn_of_accepts {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert}
    {sigs : Slice (Std.U32 × Std.U32)} {g : Nat} {d : CutFnData}
    (hd : d.Accepts low target mach certs sigs g) {S : Nat → Prop}
    (takes : ∀ n, BeamcProofs.RouteB.Checker.LitLeaves.TakesLit d.mf n → S n.val) :
    BeamcProofs.RouteB.Cut.Word.LitsIn S d.arE := by
  obtain ⟨v, hv, hl⟩ := hd.lits
  exact BeamcProofs.RouteB.Checker.LitLeaves.litsIn_of_check hv hl takes (List.prefix_refl _)

/-- **Every path of a cut of `X_g` has an accepted run** (`acc_of_checkMach` with its inputs from
the acceptance). -/
theorem acc_cutCtxOf {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert} {sigs : Slice (Std.U32 × Std.U32)}
    {g : Nat} {d : CutFnData} (hd : d.Accepts low target mach certs sigs g)
    (E : CutEnv World) (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable)
    (takes : ∀ n, BeamcProofs.RouteB.Checker.LitLeaves.TakesLit d.mf n → (E.litAddr n.val).isSome = true) :
    ∀ x ci, ci < (cutCtxOf E p t g d).segs.val.length →
      PathOfCut (cutCtxOf E p t g d).cert.cut x ci →
      ∃ (pi ci' : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64),
        pi.val = x ∧ ci'.val = ci ∧ Accepted (cutCtxOf E p t g d) pi ci' ar0 w0 := by
  exact BeamcProofs.CertCheck.CheckMachAll.acc_of_checkMach BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows
    (X := cutCtxOf E p t g d) (vals := d.vals) hd.listed rfl hd.bifs hd.facts (typedRun_of hd)
    (litsIn_of_accepts hd takes)
    (fun i n r hn hl => ⟨r, BeamcProofs.CertCheck.RegRoles.checkMach_leaves hd.checked i n r hn hl, rfl⟩) rfl
    (segs_le_cutCtxOf hd E p t)

/-! ## PATHS-OF-EXISTS -/

/-- **The listed paths of `X`**: for each certificate path `x` and segment `ci` such that `x` is a
path of cut `ci` with an arm run in segment `ci`, the `CPath` of that run (the run is unique,
`armRun_func`). -/
noncomputable def pathsOf (X : CutCtx World) : List CPath := by
  classical
  exact X.cert.cut.paths.val.zipIdx.flatMap fun pcx =>
    X.segs.val.zipIdx.filterMap fun sci =>
      if h : ∃ tr, PathOfCut X.cert.cut pcx.2 sci.2 ∧ ArmRun sci.1 0 pcx.1.g_arms.val tr then
        some (cpathOf X.f X.cert.cut sci.1 pcx.1 sci.2 h.choose)
      else none

/-- **PATHS-OF-EXISTS**: `pathsOf X` are exactly the certificate's paths (`PathsOf`). -/
theorem pathsOf_spec (X : CutCtx World) : PathsOf X (pathsOf X) := by
  classical
  intro q
  unfold pathsOf
  simp only [List.mem_flatMap, List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨pc, x, hx, s, ci, hs, hq⟩
    rw [List.mk_mem_zipIdx_iff_getElem?] at hx hs
    obtain ⟨hxl, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hsl, rfl⟩ := List.getElem?_eq_some_iff.mp hs
    split at hq
    · rename_i h
      cases hq
      exact ⟨x, ci, hxl, hsl, h.choose, h.choose_spec.1, h.choose_spec.2, rfl⟩
    · cases hq
  · rintro ⟨x, ci, hx, hs, tr, hpoc, hrun, rfl⟩
    refine ⟨X.cert.cut.paths.val[x], x, List.mk_mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_getElem hx), X.segs.val[ci], ci, List.mk_mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_getElem hs), ?_⟩
    have h : ∃ tr, PathOfCut X.cert.cut x ci ∧
        ArmRun X.segs.val[ci] 0 (X.cert.cut.paths.val[x]).g_arms.val tr := ⟨tr, hpoc, hrun⟩
    rw [dif_pos h]
    have e : h.choose = tr :=
      BeamcProofs.CertCheck.CutEndLabel.armRun_func h.choose_spec.2 hrun rfl
    rw [e]

end BeamcProofs.Top.CutCtxOf
