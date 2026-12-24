/-
# The program header on the CUT-SWITCH route (`CUT_HEADER`, #1651c-(a))

`check_program_cut` runs `cut_header` before any function check: fewer than `CUT_MAX_FUNCS`
functions, and every selected function has its source function's id, arity and number of results (the strict
route's reason 52 and `linear_cert_header`; the results are CUT-NRETS), fail closed. `cut_header_of_cut` reads these
facts off an accepting `check_program_cut`, as `check_program_strict_ok` reads them off the strict checker; the
selected function's header on a CUT run (`ImageFuns.sel_header_cut`) is this. `cut_nrets_of_cut` reads the
results, for `CutProg.progStat_of` (`FnStat.tie`).
-/
import BeamcProofs.Sim.F0.CertBridgeAssemble
import BeamcProofs.Top.Pipeline

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.CutHeader

open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Top
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok)

/-- Induction over an Aeneas `loop` on a measure (as `NoLiteralLeaCut`'s). -/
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

/-- `cut_header_fn_ok` accepting: the selected function has the source function's id, arity and number of results. -/
theorem cut_header_fn_ok_true {f : ssa.SsaFunction} {mf : mach.PhysMachFunction}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.cut_header_fn_ok f mf = ok true) :
    mf.id = f.id ∧ mf.arity = f.arity ∧ mf.nrets.val = f.ret_types.val.length := by
  have no : ∀ {q : Prop}, (ok false : Result Bool) = ok true → q :=
    fun e => absurd (Result.ok_injective e) (by decide)
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.cut_header_fn_ok at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hbt : b = true
  swap
  · rw [if_neg hbt] at h; exact no h
  rw [if_pos hbt] at h
  have hid : mf.id = f.id := by
    unfold BeamcCore.CertCheck.ssa.FuncId.Insts.CoreCmpPartialEqFuncId.eq at hb
    rw [hbt] at hb
    exact of_decide_eq_true (Result.ok_injective hb)
  by_cases har : mf.arity = f.arity
  swap
  · rw [if_neg har] at h; exact no h
  rw [if_pos har] at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have ei : UScalar.cast .Usize mf.nrets = i := Result.ok_injective hi
  have e : i = alloc.vec.Vec.len f.ret_types := of_decide_eq_true (Result.ok_injective h)
  refine ⟨hid, har, ?_⟩
  rw [← BeamcProofs.Ssa.cast_usize mf.nrets, ei, e]
  simp [alloc.vec.Vec.len]

/-- `cut_header`'s first loop ending with `true`: every function below `n` and below the source
program's length passed `cut_header_fn_ok`. -/
theorem cut_header_loop0_true {low : lower_rt.LowProgram}
    {v : alloc.vec.Vec mach.PhysMachFunction} {n : Std.Usize} {r : lower_rt.LowProgram × Std.Usize × Bool}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.cut_header_loop0 low v n 0#usize true = ok r)
    (hr : r.2.2 = true) :
    ∀ j (hj : j < n.val) (hl : j < low.functions.val.length) (hv : j < v.val.length),
      BeamcCore.CertCheck.certcheck_mach.path_check.cut_header_fn_ok
        (low.functions.val[j]).ssa v.val[j] = ok true := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.cut_header_loop0 at h
  refine loop_ind _ (fun x => 2 * (n.val - x.1.val) + x.2.toNat)
    (fun x => x.2 = true → ∀ j (hj : j < x.1.val) (hl : j < low.functions.val.length)
      (hv : j < v.val.length),
      BeamcCore.CertCheck.certcheck_mach.path_check.cut_header_fn_ok
        (low.functions.val[j]).ssa v.val[j] = ok true)
    (fun y => y.2.2 = true → ∀ j (hj : j < n.val) (hl : j < low.functions.val.length)
      (hv : j < v.val.length),
      BeamcCore.CertCheck.certcheck_mach.path_check.cut_header_fn_ok
        (low.functions.val[j]).ssa v.val[j] = ok true)
    ?_ (0#usize, true) r (fun _ j hj => absurd hj (by simp)) h hr
  rintro ⟨fi, ok1⟩ hI
  dsimp only at hI ⊢
  constructor
  · intro y hy
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.cut_header_loop0.body at hy
    dsimp only at hy
    split at hy
    · rename_i hn
      split at hy
      · rename_i hl
        split at hy
        · obtain ⟨lf, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨pmf, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨ok2, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          split at hy
          · obtain ⟨fi1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            simp at hy
          · simp at hy
        · rename_i hok
          cases Result.ok_injective hy
          intro h1; simp_all
      · rename_i hl
        have hl' : ¬ fi.val < low.functions.val.length := by simpa [alloc.vec.Vec.len] using hl
        cases Result.ok_injective hy
        intro h1 j hj hjl hv
        exact hI h1 j (by omega) hjl hv
    · rename_i hn
      have hn' : ¬ fi.val < n.val := hn
      cases Result.ok_injective hy
      intro h1 j hj hjl hv
      exact hI h1 j (by omega) hjl hv
  · intro x' hx'
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.cut_header_loop0.body at hx'
    dsimp only at hx'
    split at hx'
    · rename_i hn
      have hn' : fi.val < n.val := hn
      split at hx'
      · rename_i hl
        have hl' : fi.val < low.functions.val.length := by simpa [alloc.vec.Vec.len] using hl
        split at hx'
        · rename_i hok
          obtain ⟨lf, hlf, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          obtain ⟨_, hlf'⟩ := vidx_ok _ _ _ hlf
          obtain ⟨pmf, hpmf, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          obtain ⟨hpi, hpmf'⟩ := vidx_ok _ _ _ hpmf
          obtain ⟨ok2, hok2, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          split at hx'
          · rename_i hok2t
            obtain ⟨fi1, hfi1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
            have hfi1v := add1_ok _ _ hfi1
            have e := Result.ok_injective hx'
            simp only [ControlFlow.cont.injEq] at e
            subst e
            refine ⟨fun _ j hj hjl hv => ?_, by
              show 2 * (n.val - fi1.val) + ok2.toNat < 2 * (n.val - fi.val) + ok1.toNat
              rw [hok, hok2t]; simp only [Bool.toNat_true]; omega⟩
            have hj' : j < fi1.val := hj
            rcases Nat.lt_or_ge j fi.val with lt | ge
            · exact hI hok j lt hjl hv
            · have e2 : j = fi.val := by omega
              subst e2
              rw [hok2t] at hok2
              rw [hlf', hpmf'] at hok2
              exact hok2
          · rename_i hok2f
            have e := Result.ok_injective hx'
            simp only [ControlFlow.cont.injEq] at e
            subst e
            refine ⟨fun h2 => absurd h2 hok2f, by
              show 2 * (n.val - fi.val) + ok2.toNat < 2 * (n.val - fi.val) + ok1.toNat
              rw [hok]; cases ok2 <;> simp_all⟩
        · simp at hx'
      · simp at hx'
    · simp at hx'

/-- The program header of an accepted `check_program_cut`, with each function's number of results. -/
private theorem header_of_cut {low : lower_rt.LowProgram} {target : Target}
    {mach : mach.PhysMachProgram} {certs : Slice certfmt.Cert} {fi : Std.Usize} {code : Std.U8}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut low target mach certs =
      ok (fi, code)) (hv : code = BeamcCore.CertCheck.opt_verify.VALID) :
    mach.functions.val.length < 4294967271 ∧ low.functions.val.length = mach.functions.val.length ∧
      ∀ (g : Nat) (hg : g < mach.functions.val.length) (hl : g < low.functions.val.length),
        mach.functions.val[g].id = (low.functions.val[g]).ssa.id ∧
          mach.functions.val[g].arity = (low.functions.val[g]).ssa.arity ∧
          mach.functions.val[g].nrets.val = (low.functions.val[g]).ssa.ret_types.val.length := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    exact absurd hv (by
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.CUT_NO_SEGMENTS
        BeamcCore.CertCheck.opt_verify.VALID
      decide)
  · rename_i hlen
    have hlen' : low.functions.val.length = mach.functions.val.length := by
      simpa [alloc.vec.Vec.len] using hlen
    obtain ⟨⟨sigs, bad⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if bad < mach.functions.len then _ else _) = _ at h
    split at h
    · cases Result.ok_injective h
      exact absurd hv (by
        unfold BeamcCore.CertCheck.certcheck_mach.path_check.CUT_ABI
          BeamcCore.CertCheck.opt_verify.VALID
        decide)
    · obtain ⟨⟨i1, i2⟩, hhdr, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if (i2 != BeamcCore.CertCheck.opt_verify.VALID) = true then _ else _) = _ at h
      split at h
      · rename_i hne
        cases Result.ok_injective h
        rw [hv] at hne
        simp at hne
      · rename_i hvalid
        have hi2 : i2 = BeamcCore.CertCheck.opt_verify.VALID :=
          UScalar.eq_of_val_eq (by simpa using hvalid)
        unfold BeamcCore.CertCheck.certcheck_mach.path_check.cut_header at hhdr
        dsimp only at hhdr
        split at hhdr
        · cases Result.ok_injective hhdr
          exact absurd hi2 (by
            unfold BeamcCore.CertCheck.certcheck_mach.path_check.CUT_HEADER
              BeamcCore.CertCheck.opt_verify.VALID
            decide)
        · rename_i hmax
          have hmax' : mach.functions.val.length < 4294967271 := by
            have := hmax
            simp only [BeamcCore.CertCheck.certcheck_mach.path_check.CUT_MAX_FUNCS, ge_iff_le,
              not_le, alloc.vec.Vec.len] at this
            scalar_tac
          obtain ⟨⟨low1, fi0, ok1⟩, hloop, hhdr⟩ := (bind_eq_ok _ _ _).mp hhdr
          change (if ok1 = true then _ else _) = _ at hhdr
          split at hhdr
          · rename_i hok1
            refine ⟨hmax', hlen', fun g hg hl => ?_⟩
            have all := cut_header_loop0_true hloop hok1 g (by simpa [alloc.vec.Vec.len] using hg) hl hg
            exact cut_header_fn_ok_true all
          · cases Result.ok_injective hhdr
            exact absurd hi2 (by
              unfold BeamcCore.CertCheck.certcheck_mach.path_check.CUT_HEADER
                BeamcCore.CertCheck.opt_verify.VALID
              decide)

/-- **The program header on Route B**: `check_program_cut` accepting means the selected program
has as many functions as the lowered one, fewer than `CUT_MAX_FUNCS` (4294967271), and each has
its source function's id and arity. -/
theorem cut_header_of_cut {low : lower_rt.LowProgram} {target : Target}
    {mach : mach.PhysMachProgram} {certs : Slice certfmt.Cert} {fi : Std.Usize} {code : Std.U8}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut low target mach certs =
      ok (fi, code)) (hv : code = BeamcCore.CertCheck.opt_verify.VALID) :
    mach.functions.val.length < 4294967271 ∧ low.functions.val.length = mach.functions.val.length ∧
      ∀ (g : Nat) (hg : g < mach.functions.val.length) (hl : g < low.functions.val.length),
        mach.functions.val[g].id = (low.functions.val[g]).ssa.id ∧
          mach.functions.val[g].arity = (low.functions.val[g]).ssa.arity := by
  obtain ⟨lt, len, hdr⟩ := header_of_cut h hv
  exact ⟨lt, len, fun g hg hl => ⟨(hdr g hg hl).1, (hdr g hg hl).2.1⟩⟩

/-- **CUT-NRETS**: a selected function of an accepted `check_program_cut` has its source function's number of
results. -/
theorem cut_nrets_of_cut {low : lower_rt.LowProgram} {target : Target}
    {mach : mach.PhysMachProgram} {certs : Slice certfmt.Cert} {fi : Std.Usize} {code : Std.U8}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.check_program_cut low target mach certs =
      ok (fi, code)) (hv : code = BeamcCore.CertCheck.opt_verify.VALID) (g : Nat)
    (hg : g < mach.functions.val.length) (hl : g < low.functions.val.length) :
    mach.functions.val[g].nrets.val = (low.functions.val[g]).ssa.ret_types.val.length :=
  ((header_of_cut h hv).2.2 g hg hl).2.2

end BeamcProofs.Top.CutHeader
