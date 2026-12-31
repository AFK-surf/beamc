import BeamcProofs.RouteB.E2.Control

/-!
# T14-MAKEFUN: the producer's `sigs` are the source's parameter counts

`check_program_cut`'s first loop builds the signature table the producer reads (`sigs`): entry `g` is
the source function's own parameter count (`entry_params`), and a selected program that claims another
`nparams` is refused (`CUT_ABI`). `sigsOf_loop0`: when that loop leaves `bad = n` (no refusal), every
entry of `sigs` is its source function's `entry_params`, exactly (no truncation by the `as u32`: the
count equals a `u32`, the selected `nparams`). `nretsOf_loop0`: the second entries are the selected functions'
own `nrets`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.E2

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-- Every entry of `sigs` is the source parameter count of its function. -/
def SigsOf (low : List BeamcCore.Mach.lower_rt.LowFunction) (sigs : List (Std.U32 × Std.U32)) : Prop :=
  ∀ (g : Nat) (np nr : Std.U32), sigs[g]? = some (np, nr) →
    ∃ (lf : BeamcCore.Mach.lower_rt.LowFunction) (m : Std.Usize), low[g]? = some lf ∧
    certcheck_mach.path_check.entry_params lf.ssa = ok m ∧ m.val = np.val

/-- Every entry of `sigs` has the selected function's own number of results. -/
def NretsOf (fns : List BeamcCore.Mach.mach.PhysMachFunction) (sigs : List (Std.U32 × Std.U32)) : Prop :=
  ∀ (g : Nat) (np nr : Std.U32), sigs[g]? = some (np, nr) → ∃ mf, fns[g]? = some mf ∧ mf.nrets = nr

private theorem sigs_loop_ind {α β} (body : α → Result (ControlFlow α β)) (μ : α → Nat) (I : α → Prop)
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

private theorem u32_usize (x : Std.U32) : (UScalar.cast .Usize x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

/-- **The first loop of `check_program_cut`**: with no function refused (`bad = n`), `sigs` is the
source's parameter counts. -/
theorem sigsOf_loop0 {low : alloc.vec.Vec BeamcCore.Mach.lower_rt.LowFunction}
    {fns : alloc.vec.Vec BeamcCore.Mach.mach.PhysMachFunction} {n bad : Std.Usize}
    {sigs : alloc.vec.Vec (Std.U32 × Std.U32)}
    (h : certcheck_mach.path_check.check_program_cut_loop0 low fns n
      (alloc.vec.Vec.new (Std.U32 × Std.U32)) 0#usize n = ok (sigs, bad)) (hbad : ¬ bad < n) :
    SigsOf low.val sigs.val := by
  unfold certcheck_mach.path_check.check_program_cut_loop0 at h
  let I : alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize × Std.Usize → Prop := fun x =>
    x.1.val.length = x.2.1.val ∧ x.2.1.val ≤ n.val ∧ x.2.2.val ≤ n.val ∧
    (x.2.2 = n → SigsOf low.val x.1.val)
  let Q : alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize → Prop := fun y =>
    y.2.val ≤ n.val ∧ (y.2 = n → SigsOf low.val y.1.val)
  have fin := sigs_loop_ind
    (fun (x : alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize × Std.Usize) =>
      certcheck_mach.path_check.check_program_cut_loop0.body low fns n x.1 x.2.1 x.2.2)
    (fun x => n.val - x.2.1.val) I Q ?_ (alloc.vec.Vec.new (Std.U32 × Std.U32), 0#usize, n) (sigs, bad)
    ⟨by simp, by simp, le_rfl, fun _ => by intro g np nr hg; simp [alloc.vec.Vec.new] at hg⟩ h
  · obtain ⟨hle, hs⟩ := fin
    dsimp only at hle hs
    exact hs (UScalar.eq_of_val_eq (by
      have : ¬ bad.val < n.val := hbad
      omega))
  rintro ⟨s, k, b⟩ ⟨hlen, hkn, hbn, hs⟩
  dsimp only at hlen hkn hbn hs
  constructor
  · intro y hy
    dsimp only at hy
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
    · have e := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact ⟨hbn, hs⟩
  · intro x' hy
    dsimp only at hy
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
    obtain ⟨c, hc, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨pmf, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨s1, hs1, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨k1, hk1, hy⟩ := (bind_eq_ok _ _ _).mp hy
    have e := Result.ok_injective hy
    simp only [ControlFlow.cont.injEq] at e
    subst e
    obtain ⟨hl, hlfe⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hlf
    have ec : UScalar.cast .U32 np = c := Result.ok_injective hc
    have es := BeamcProofs.Ssa.push_ok _ _ _ hs1
    have ek : k1.val = k.val + 1 := add1_val hk1
    -- `bad` after the step: `n` only when it was `n` and the selected `nparams` is the source's count
    have key : b1.val ≤ n.val ∧ (b1 = n → b = n ∧ np.val < 2 ^ 32) := by
      split at hb1
      · rename_i hbeq
        obtain ⟨pm, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
        obtain ⟨i, hi, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
        have ei : UScalar.cast .Usize pm.nparams = i := Result.ok_injective hi
        split at hb1
        · cases Result.ok_injective hb1
          exact ⟨hk'.le, fun he => absurd (congrArg UScalar.val he) (by omega)⟩
        · rename_i hne
          cases Result.ok_injective hb1
          refine ⟨hbn, fun _ => ⟨hbeq, ?_⟩⟩
          have hi' : i.val = np.val := by simpa using hne
          rw [← hi', ← ei, u32_usize]
          exact pm.nparams.bv.isLt
      · rename_i hbne
        cases Result.ok_injective hb1
        exact ⟨hbn, fun he => absurd he hbne⟩
    refine ⟨⟨?_, ?_, key.1, ?_⟩, ?_⟩
    · show s1.val.length = k1.val
      rw [es, ek]; simp [hlen]
    · show k1.val ≤ n.val
      omega
    · show b1 = n → SigsOf low.val s1.val
      intro hb
      obtain ⟨hbb, hlt⟩ := key.2 hb
      intro g q nr hg
      rw [es] at hg
      by_cases hgk : g < s.val.length
      · rw [List.getElem?_append_left hgk] at hg
        exact hs hbb g q nr hg
      · have hge : g = s.val.length := by
          have := (List.getElem?_eq_some_iff.mp hg).1
          simp at this
          omega
        subst hge
        simp at hg
        obtain ⟨hq, -⟩ := hg
        refine ⟨lf, np, ?_, hnp, ?_⟩
        · rw [hlen, hlfe]; exact List.getElem?_eq_getElem hl
        · rw [← hq, ← ec]
          exact (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
            show np.val < 2 ^ 32
            exact hlt)).symm
    · show n.val - k1.val < n.val - k.val
      omega

/-- **The first loop of `check_program_cut`** writes the selected functions' `nrets` (CUT-NRETS compares them with
the source's, `CutHeader.cut_nrets_of_cut`). -/
theorem nretsOf_loop0 {low : alloc.vec.Vec BeamcCore.Mach.lower_rt.LowFunction}
    {fns : alloc.vec.Vec BeamcCore.Mach.mach.PhysMachFunction} {n bad : Std.Usize}
    {sigs : alloc.vec.Vec (Std.U32 × Std.U32)}
    (h : certcheck_mach.path_check.check_program_cut_loop0 low fns n
      (alloc.vec.Vec.new (Std.U32 × Std.U32)) 0#usize n = ok (sigs, bad)) : NretsOf fns.val sigs.val := by
  unfold certcheck_mach.path_check.check_program_cut_loop0 at h
  refine sigs_loop_ind
    (fun (x : alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize × Std.Usize) =>
      certcheck_mach.path_check.check_program_cut_loop0.body low fns n x.1 x.2.1 x.2.2)
    (fun x => n.val - x.2.1.val)
    (fun x => x.1.val.length = x.2.1.val ∧ NretsOf fns.val x.1.val) (fun y => NretsOf fns.val y.1.val)
    ?_ (alloc.vec.Vec.new (Std.U32 × Std.U32), 0#usize, n) (sigs, bad)
    ⟨by simp, by intro g np nr hg; simp [alloc.vec.Vec.new] at hg⟩ h
  rintro ⟨s, k, b⟩ ⟨hlen, hs⟩
  dsimp only at hlen hs
  constructor
  · intro y hy
    dsimp only at hy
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
    · have e := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact hs
  · intro x' hy
    dsimp only at hy
    unfold certcheck_mach.path_check.check_program_cut_loop0.body at hy
    split at hy
    swap
    · have e := Result.ok_injective hy
      simp at e
    rename_i hk
    have hk' : k.val < n.val := hk
    obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨pmf, hpmf, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨s1, hs1, hy⟩ := (bind_eq_ok _ _ _).mp hy
    obtain ⟨k1, hk1, hy⟩ := (bind_eq_ok _ _ _).mp hy
    have e := Result.ok_injective hy
    simp only [ControlFlow.cont.injEq] at e
    subst e
    obtain ⟨hm, hme⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hpmf
    have es := BeamcProofs.Ssa.push_ok _ _ _ hs1
    have ek : k1.val = k.val + 1 := add1_val hk1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show s1.val.length = k1.val
      rw [es, ek]; simp [hlen]
    · show NretsOf fns.val s1.val
      intro g q nr hg
      rw [es] at hg
      by_cases hgk : g < s.val.length
      · rw [List.getElem?_append_left hgk] at hg
        exact hs g q nr hg
      · have hge : g = s.val.length := by
          have := (List.getElem?_eq_some_iff.mp hg).1
          simp at this
          omega
        subst hge
        simp at hg
        refine ⟨pmf, ?_, hg.2⟩
        rw [hlen, hme]
        exact List.getElem?_eq_getElem hm
    · show n.val - k1.val < n.val - k.val
      omega

end BeamcProofs.RouteB.E2
