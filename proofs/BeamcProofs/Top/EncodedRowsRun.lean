/-
`P-B2` of a certified run (`BackendParts.encodedRows`): the image's stack-map table holds the
selected rows at the return addresses, for every function of the stack-map witness `fnsOf`.

`finish_checked` returns the ends' encoding with the stack maps `verify_encoded_layout` accepted
(`finish_checked_rows`); V1b's `encodedRowsSound` (乙) gives `P-B2` for every Mach function `i` at
the validator's own return addresses `retOf (retsRow rets i)`. The witnesses `retAddrW` / `retainedW`
read that row at the index `fnsOf` picks for an SSA function (the same `Classical.choose`), so
`fnsOf`'s `FunctionMaps` and the witnesses name one Mach function.
-/
import BeamcProofs.Top.FnsPipeline
import BeamcProofs.Top.OrchAtoms
import BeamcProofs.EncodeVerifyRows

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.Orch
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt BeamcProofs.Top

theorem finish_checked_rows {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    (m : mach.PhysMachProgram) (target : Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1)) :
    ∃ out w x, BeamcCore.Verify.encode.verify.verify_encoded_layout m out w = ok (.Ok x) ∧
      img.stack_maps = out.stack_maps := by
  unfold BeamcCore.Orch.finish_checked at h
  try dsimp only at h
  obtain ⟨⟨rr, ends1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  cases rr with
  | Err e =>
    exfalso
    have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
    subst hcf'
    simp [residual_err, bind_ok] at h
  | Ok val =>
    have hcf' := Result.ok_injective ((branch_ok val).symm.trans hcf)
    subst hcf'
    obtain ⟨out, w⟩ := val
    try dsimp only at h
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    split at h
    · exfalso
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      simp at h
    · cases c
      · obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
        cases r1 with
        | Err e =>
          exfalso
          have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf1)
          subst hcf'
          simp [residual_err, bind_ok] at h
        | Ok val1 =>
          refine ⟨out, w, val1, hr1, ?_⟩
          have hcf' := Result.ok_injective ((branch_ok val1).symm.trans hcf1)
          subst hcf'
          obtain ⟨sites, steps, rets⟩ := val1
          try dsimp only at h
          obtain ⟨⟨r2, ends2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
          cases r2 with
          | Err e =>
            exfalso
            have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf2)
            subst hcf'
            simp [residual_err, bind_ok] at h
          | Ok val2 =>
            have hcf' := Result.ok_injective ((branch_ok val2).symm.trans hcf2)
            subst hcf'
            obtain ⟨atoms, tail, localFuns⟩ := val2
            try dsimp only at h
            obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
            try dsimp only at h
            split at h
            · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              try dsimp only at h
              split at h
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              try dsimp only at h
              split at h
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
              obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
              try dsimp only at h
              split at h
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
              · try dsimp only at h
                obtain ⟨⟨r3, v⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                cases r3
                · have h' := Result.ok_injective h
                  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
                  rw [← h'.1]
                · exfalso
                  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  simp at h
            · exfalso
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              simp at h

      · obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
        cases r1 with
        | Err e =>
          exfalso
          have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf1)
          subst hcf'
          simp [residual_err, bind_ok] at h
        | Ok val1 =>
          obtain ⟨w', hw'⟩ := certified_layout m out w val1 hr1
          refine ⟨out, w', val1, hw', ?_⟩
          have hcf' := Result.ok_injective ((branch_ok val1).symm.trans hcf1)
          subst hcf'
          obtain ⟨sites, steps, rets⟩ := val1
          try dsimp only at h
          obtain ⟨⟨r2, ends2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
          cases r2 with
          | Err e =>
            exfalso
            have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf2)
            subst hcf'
            simp [residual_err, bind_ok] at h
          | Ok val2 =>
            have hcf' := Result.ok_injective ((branch_ok val2).symm.trans hcf2)
            subst hcf'
            obtain ⟨atoms, tail, localFuns⟩ := val2
            try dsimp only at h
            obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
            try dsimp only at h
            split at h
            · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              try dsimp only at h
              split at h
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              try dsimp only at h
              split at h
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
              obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
              try dsimp only at h
              split at h
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
              · try dsimp only at h
                obtain ⟨⟨r3, v⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                cases r3
                · have h' := Result.ok_injective h
                  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
                  rw [← h'.1]
                · exfalso
                  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  simp at h
            · exfalso
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              simp at h


end BeamcProofs.Top.Orch

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt BeamcProofs.EncodeVerify BeamcProofs.Sim

/-- The validator's safepoint row (`safepoint_rets`) of the Mach function `fnsOf` picks for `f`
(the same choice), `[]` where `fnsOf` has none. -/
noncomputable def retRowW (st : Stages) (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool)))
    (f : ssa.SsaFunction) : List (Std.U32 × Bool) :=
  open Classical in
  if h : ∃ p : Nat × lower_rt.LowFunction × mach.PhysMachFunction,
      st.low.functions.val[p.1]? = some p.2.1 ∧ p.2.1.ssa = f ∧
      st.mach.functions.val[p.1]? = some p.2.2 then
    retsRow rets (Classical.choose h).1
  else []

/-- [W] `BackendParts.retAddr`: safepoint `j`'s return address in `f`'s validated row. -/
noncomputable def retAddrW (st : Stages) (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool)))
    (f : ssa.SsaFunction) : Nat → Option Nat :=
  retOf (retRowW st rets f)

/-- [W] `BackendParts.retained`: whether safepoint `j` of `f` kept its row. -/
noncomputable def retainedW (st : Stages) (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool)))
    (f : ssa.SsaFunction) : Nat → Bool :=
  keptOf (retRowW st rets f)

/-- **`P-B2` from an accepted `verify_encoded_layout`** of `st.mach`, for an image whose stack-map
lookup is the validated program's. -/
theorem encodedRows_of_verify {st : Stages} {img : Image} {out : BeamcCore.Verify.encode.CompiledProgram}
    {w : BeamcCore.Verify.encode.EncodeWitness} {reds steps rets}
    (hv : BeamcCore.Verify.encode.verify.verify_encoded_layout st.mach out w =
      ok (.Ok (reds, steps, rets)))
    (himg : img.stackMap = stackMapOf out)
    (extra : lower_rt.LowFunction → mach.PhysMachFunction →
      lower_rt.BsWebs × SsaToMach.MachLowerStackMap.StackMapInputs × List Nat) :
    ∀ f fm, fnsOf st extra f = some fm →
      SsaToMach.P_B2 img.stackMap (retAddrW st rets f) (retainedW st rets f) fm.maps.val
        fm.frame.val := by
  intro f fm h
  unfold fnsOf at h
  split at h
  · rename_i hex
    cases h
    have hrow : retRowW st rets f = retsRow rets (Classical.choose hex).1 := by
      unfold retRowW; rw [dif_pos hex]
    obtain ⟨-, -, h3⟩ := Classical.choose_spec hex
    simp only [retAddrW, retainedW, hrow, himg]
    exact BeamcProofs.EncodeVerify.Rows.encodedRowsSound _ _ _ _ _ _ hv _ _ h3
  · cases h

/-- **`BackendParts.encodedRows` for every finished run** (`Production.Finished`, the last
conjunct of `CertifiedRun`): the validator's safepoint rows `rets` of the run's
`verify_encoded_layout`, read by `retAddrW` / `retainedW` at `fnsOf`'s index, meet `P-B2` against
the image's stack-map table, for any `extra`. -/
theorem encodedRows_of_finished {prod : Production} {mode : Std.U64} {eR e1 : prod.Ends}
    {st : Stages} {target : Target} {img : Image}
    (fin : prod.Finished mode eR st.mach target img e1) :
    ∃ (out : BeamcCore.Verify.encode.CompiledProgram) (w : BeamcCore.Verify.encode.EncodeWitness)
      (reds : alloc.vec.Vec (Std.U32 × Std.U32)) (steps : alloc.vec.Vec (alloc.vec.Vec Std.U32))
      (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))),
      BeamcCore.Verify.encode.verify.verify_encoded_layout st.mach out w =
        ok (.Ok (reds, steps, rets)) ∧ img.stackMap = stackMapOf out ∧
      ∀ extra f fm, fnsOf st extra f = some fm →
        SsaToMach.P_B2 img.stackMap (retAddrW st rets f) (retainedW st rets f) fm.maps.val
          fm.frame.val := by
  obtain ⟨fo, hfin, rfl⟩ := fin
  obtain ⟨out, w, ⟨reds, steps, rets⟩, hv, hsm⟩ := Orch.finish_checked_rows _ _ _ _ _ _ _ hfin
  have himg : (Image.ofProgram fo).stackMap = stackMapOf out := by
    funext pc
    simp only [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, stackMapOf, hsm]
  exact ⟨out, w, reds, steps, rets, hv, himg, fun extra => encodedRows_of_verify hv himg extra⟩

end BeamcProofs.Top
