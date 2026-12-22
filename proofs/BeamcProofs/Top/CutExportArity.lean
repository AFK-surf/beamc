import BeamcProofs.Top.CutHeader
import BeamcProofs.Top.CutCtxOf

/-!
# Every export's arity on the CUT-SWITCH route (`CUT_EXPORT_ARITY`, G7)

`cut_header`'s second loop (#1977) checks each export row of the lowered program: its function is a
position below the selected program's length, and its arity is that function's entry parameter count.
`export_arity_of_cut` reads this off an accepting `check_program_cut`, at the function whose id the row
names, given that ids are positions: the premise `exportArity` of `CutMachBoot.machBoot_wiring_cut`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.CutExportArity

open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok cast_usize)
open BeamcCore.CertCheck

/-- Induction over an Aeneas `loop` on a measure (as `CutHeader`'s). -/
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

/-- `cut_header`'s first loop returns the lowered program it was given. -/
theorem cut_header_loop0_low {low : lower_rt.LowProgram}
    {v : alloc.vec.Vec mach.PhysMachFunction} {n : Std.Usize} {x : Std.Usize × Bool}
    {r : lower_rt.LowProgram × Std.Usize × Bool}
    (h : certcheck_mach.path_check.cut_header_loop0 low v n x.1 x.2 = ok r) : r.1 = low := by
  unfold certcheck_mach.path_check.cut_header_loop0 at h
  refine loop_ind _ (fun x => 2 * (n.val - x.1.val) + x.2.toNat) (fun _ => True)
    (fun y => y.1 = low) ?_ (x.1, x.2) r trivial h
  rintro ⟨fi, ok1⟩ -
  dsimp only
  constructor
  · intro y hy
    unfold certcheck_mach.path_check.cut_header_loop0.body at hy
    dsimp only at hy
    split at hy
    · split at hy
      · split at hy
        · obtain ⟨lf, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨pmf, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨ok2, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          split at hy
          · obtain ⟨fi1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            simp at hy
          · simp at hy
        · cases Result.ok_injective hy; rfl
      · cases Result.ok_injective hy; rfl
    · cases Result.ok_injective hy; rfl
  · intro x' hx'
    refine ⟨trivial, ?_⟩
    unfold certcheck_mach.path_check.cut_header_loop0.body at hx'
    dsimp only at hx'
    split at hx'
    · rename_i hn
      have hn' : fi.val < n.val := hn
      split at hx'
      · split at hx'
        · rename_i hok
          obtain ⟨lf, -, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          obtain ⟨pmf, -, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          obtain ⟨ok2, -, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
          split at hx'
          · rename_i hok2
            obtain ⟨fi1, hfi1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
            have hfi1v := add1_ok _ _ hfi1
            have e := Result.ok_injective hx'
            simp only [ControlFlow.cont.injEq] at e
            subst e
            show 2 * (n.val - fi1.val) + ok2.toNat < 2 * (n.val - fi.val) + ok1.toNat
            rw [hok, hok2]; simp only [Bool.toNat_true]; omega
          · rename_i hok2
            have e := Result.ok_injective hx'
            simp only [ControlFlow.cont.injEq] at e
            subst e
            show 2 * (n.val - fi.val) + ok2.toNat < 2 * (n.val - fi.val) + ok1.toNat
            rw [hok]; cases ok2 <;> simp_all
        · simp at hx'
      · simp at hx'
    · simp at hx'

/-- `cut_header`'s second loop ending with `true`: every export row passed `export_arity_ok`. -/
theorem cut_header_loop1_true {low : lower_rt.LowProgram} {n : Std.Usize} {r : Std.Usize × Bool}
    (h : certcheck_mach.path_check.cut_header_loop1 low n 0#usize 0#usize true = ok r)
    (hr : r.2 = true) :
    ∀ row ∈ low.exports.val, certcheck_mach.path_check.export_arity_ok low n
      (UScalar.cast .Usize row.2.2.2) row.2.2.1 = ok true := by
  suffices H : ∀ j (hj : j < low.exports.val.length),
      certcheck_mach.path_check.export_arity_ok low n
        (UScalar.cast .Usize (low.exports.val[j]).2.2.2) (low.exports.val[j]).2.2.1 = ok true by
    intro row hrow
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hrow
    exact H j hj
  unfold certcheck_mach.path_check.cut_header_loop1 at h
  refine loop_ind _ (fun x => low.exports.val.length - x.1.val)
    (fun x => x.2.2 = true → ∀ j (_ : j < x.1.val) (hj : j < low.exports.val.length),
      certcheck_mach.path_check.export_arity_ok low n
        (UScalar.cast .Usize (low.exports.val[j]).2.2.2) (low.exports.val[j]).2.2.1 = ok true)
    (fun y => y.2 = true → ∀ j (hj : j < low.exports.val.length),
      certcheck_mach.path_check.export_arity_ok low n
        (UScalar.cast .Usize (low.exports.val[j]).2.2.2) (low.exports.val[j]).2.2.1 = ok true)
    ?_ (0#usize, 0#usize, true) r (fun _ j hj => absurd hj (by simp)) h hr
  rintro ⟨e, at0, good⟩ hI
  dsimp only at hI ⊢
  constructor
  · intro y hy
    unfold certcheck_mach.path_check.cut_header_loop1.body at hy
    dsimp only at hy
    split at hy
    · split at hy
      · obtain ⟨⟨m, fn, a, fid⟩, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨at1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨good1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨e1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        simp at hy
      · rename_i hg
        cases Result.ok_injective hy
        intro h1; exact absurd h1 hg
    · rename_i hn
      have hn' : ¬ e.val < low.exports.val.length := by simpa [alloc.vec.Vec.len] using hn
      cases Result.ok_injective hy
      intro h1 j hj
      exact hI h1 j (by omega) hj
  · intro x' hx'
    unfold certcheck_mach.path_check.cut_header_loop1.body at hx'
    dsimp only at hx'
    split at hx'
    · rename_i hn
      have hn' : e.val < low.exports.val.length := by simpa [alloc.vec.Vec.len] using hn
      split at hx'
      · rename_i hg
        obtain ⟨⟨m, fn, a, fid⟩, hrow, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨_, hrow'⟩ := vidx_ok _ _ _ hrow
        obtain ⟨at1, hat, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨good1, hgood, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        obtain ⟨e1, he1, hx'⟩ := (bind_eq_ok _ _ _).mp hx'
        have he1v := add1_ok _ _ he1
        have eq := Result.ok_injective hx'
        simp only [ControlFlow.cont.injEq] at eq
        subst eq
        refine ⟨fun h2 j hj hjl => ?_, by
          show low.exports.val.length - e1.val < low.exports.val.length - e.val
          omega⟩
        have hj' : j < e1.val := hj
        rcases Nat.lt_or_ge j e.val with lt | ge
        · exact hI hg j lt hjl
        · have e2 : j = e.val := by omega
          subst e2
          rw [← hrow']
          have hat' := Result.ok_injective hat
          rw [show good1 = true from h2, ← hat'] at hgood
          exact hgood
      · simp at hx'
    · simp at hx'

/-- An accepting `check_program_cut` passed the export loop on the lowered program. -/
theorem exports_ok_of_cut {low : lower_rt.LowProgram} {target : Target}
    {mach : mach.PhysMachProgram} {certs : Slice certfmt.Cert} {fi : Std.Usize} {code : Std.U8}
    (h : certcheck_mach.path_check.check_program_cut low target mach certs = ok (fi, code))
    (hv : code = BeamcCore.CertCheck.opt_verify.VALID) :
    ∀ row ∈ low.exports.val, certcheck_mach.path_check.export_arity_ok low mach.functions.len
      (UScalar.cast .Usize row.2.2.2) row.2.2.1 = ok true := by
  unfold certcheck_mach.path_check.check_program_cut at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    exact absurd hv (by
      unfold certcheck_mach.path_check.CUT_NO_SEGMENTS BeamcCore.CertCheck.opt_verify.VALID
      decide)
  · obtain ⟨⟨sigs, bad⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if bad < mach.functions.len then _ else _) = _ at h
    split at h
    · cases Result.ok_injective h
      exact absurd hv (by
        unfold certcheck_mach.path_check.CUT_ABI BeamcCore.CertCheck.opt_verify.VALID
        decide)
    · obtain ⟨⟨i1, i2⟩, hhdr, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if (i2 != BeamcCore.CertCheck.opt_verify.VALID) = true then _ else _) = _ at h
      split at h
      · rename_i hne
        cases Result.ok_injective h
        rw [hv] at hne
        simp at hne
      · rename_i hvalid
        have hi2 : i2 = BeamcCore.CertCheck.opt_verify.VALID := UScalar.eq_of_val_eq (by simpa using hvalid)
        unfold certcheck_mach.path_check.cut_header at hhdr
        dsimp only at hhdr
        split at hhdr
        · cases Result.ok_injective hhdr
          exact absurd hi2 (by
            unfold certcheck_mach.path_check.CUT_HEADER BeamcCore.CertCheck.opt_verify.VALID
            decide)
        · obtain ⟨⟨low1, fi0, ok1⟩, hloop, hhdr⟩ := (bind_eq_ok _ _ _).mp hhdr
          have hlow : low1 = low := cut_header_loop0_low (x := (0#usize, true)) hloop
          change (if ok1 = true then _ else _) = _ at hhdr
          split at hhdr
          · obtain ⟨⟨at1, good⟩, hloop1, hhdr⟩ := (bind_eq_ok _ _ _).mp hhdr
            change (if good = true then _ else _) = _ at hhdr
            split at hhdr
            · rename_i hgood
              rw [hlow] at hloop1
              exact cut_header_loop1_true hloop1 hgood
            · cases Result.ok_injective hhdr
              exact absurd hi2 (by
                unfold certcheck_mach.path_check.CUT_EXPORT_ARITY BeamcCore.CertCheck.opt_verify.VALID
                decide)
          · cases Result.ok_injective hhdr
            exact absurd hi2 (by
              unfold certcheck_mach.path_check.CUT_HEADER BeamcCore.CertCheck.opt_verify.VALID
              decide)

/-- **An export's arity is its function's entry parameter count** (`machBoot_wiring_cut`'s
`exportArity`), given that function ids are positions (`CompileSpec.functionIds`). -/
theorem export_arity_of_cut {low : lower_rt.LowProgram} {target : Target}
    {mach : mach.PhysMachProgram} {certs : Slice certfmt.Cert} {fi : Std.Usize} {code : Std.U8}
    (h : certcheck_mach.path_check.check_program_cut low target mach certs = ok (fi, code))
    (hv : code = BeamcCore.CertCheck.opt_verify.VALID)
    (ids : ∀ (g : Nat) (lf : lower_rt.LowFunction), low.functions.val[g]? = some lf →
      lf.ssa.id.val = g) :
    ∀ e ∈ low.exports.val, ∀ (g : Nat) (lf : lower_rt.LowFunction) (b0 : ssa.SsaBlock),
      low.functions.val[g]? = some lf → lf.ssa.id = e.2.2.2 → lf.ssa.blocks.val[0]? = some b0 →
      e.2.2.1.val = b0.params.val.length := by
  intro e he g lf b0 hlf hid hb0
  have hok := exports_ok_of_cut h hv e he
  have hk : (UScalar.cast .Usize e.2.2.2 : Std.Usize).val = g := by
    rw [cast_usize, ← hid]; exact ids g lf hlf
  unfold certcheck_mach.path_check.export_arity_ok at hok
  dsimp only at hok
  split at hok
  · split at hok
    · obtain ⟨i1, hi1, hok⟩ := (bind_eq_ok _ _ _).mp hok
      obtain ⟨lf1, hlf1, hok⟩ := (bind_eq_ok _ _ _).mp hok
      obtain ⟨hlt, hlf1'⟩ := vidx_ok _ _ _ hlf1
      obtain ⟨i2, hi2, hok⟩ := (bind_eq_ok _ _ _).mp hok
      have hlfe : lf1 = lf := by
        have h1 : low.functions.val[g]? = some lf1 := by
          rw [hlf1', ← hk]; exact List.getElem?_eq_getElem hlt
        rw [hlf] at h1; exact (Option.some.inj h1).symm
      subst hlfe
      have e12 : i1 = i2 := by simpa using Result.ok_injective hok
      have ha : i1.val = e.2.2.1.val := by
        rw [← Result.ok_injective hi1]; exact cast_usize _
      have hlen := BeamcProofs.Top.CutCtxOf.entryOf_length hi2
      rw [← ha, e12, ← hlen]
      simp [BeamcProofs.Top.General.entryOf, hb0]
    · simp at hok
  · simp at hok

end BeamcProofs.Top.CutExportArity
