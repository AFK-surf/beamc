import BeamcProofs.EncodeVerifyRows
import BeamcProofs.EncodeVerifyCertified

/-!
# The certified layout check runs the literal check (`litSees_of_run`, gap 1)

`verify_encoded_layout_certified` accepting means `encode.verify.lits.check` accepted the same
program and image: `finish_walk_sites` runs `lits::check(prog, out)?` after `meta::check`
(`encode/verify.rs`), and the certified check ends in `verify_encoded_layout`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.EncodeVerify.Rows

open BeamcCore.Verify
open BeamcProofs.Top.Orch (bind_eq_ok loop_ind add1_ok branch_ok branch_err residual_err)

theorem finish_walk_sites_lits (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (out : encode.CompiledProgram) (wit : encode.EncodeWitness)
    (chunks : alloc.vec.Vec encode.verify.WalkChunk) (x)
    (h : encode.verify.finish_walk_sites prog out wit chunks = ok (.Ok x)) :
    encode.verify.lits.check prog out = ok (.Ok ()) := by
  unfold encode.verify.finish_walk_sites at h
  try dsimp only at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨labelBases, spBases⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨spPcs1, seen1, master, mout1, entries, ok1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  · split at h
    · qok h1 v1
      qok h2 v2
      try dsimp only at h
      obtain ⟨⟨rr, m1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      qbr rr val
      qok h3 v3
      qok h4 v4
      qok h5 v5
      qok h6 v6
      qok h7 v7
      qok h8 v8
      qok h9 v9
      have hx := Result.ok_injective h
      simp only [core.result.Result.Ok.injEq] at hx
      subst hx
      cases v6
      exact h6
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      simp at h


theorem verify_encoded_layout_lits (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (out : encode.CompiledProgram) (w : encode.EncodeWitness)
    (reds : alloc.vec.Vec (Std.U32 × Std.U32)) (steps : alloc.vec.Vec (alloc.vec.Vec Std.U32))
    (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool)))
    (h : encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, steps, rets))) :
    encode.verify.lits.check prog out = ok (.Ok ()) := by
  unfold encode.verify.verify_encoded_layout at h
  try dsimp only at h
  unfold encode.verify.verify_encoded_layout_loop at h
  let n := (alloc.vec.Vec.len prog.functions).val
  exact loop_ind _ (fun (z : alloc.vec.Vec encode.verify.PreparedFunc × Std.Usize) => n - z.2.val)
    (fun _ => True)
    (fun r => ∀ x : (alloc.vec.Vec (Std.U32 × Std.U32)) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
        (alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))), r = .Ok x →
      encode.verify.lits.check prog out = ok (.Ok ()))
    (by
      rintro ⟨pre, fi⟩ -
      simp only [encode.verify.verify_encoded_layout_loop.body]
      split
      · rename_i hlt
        constructor
        · intro y hy
          obtain ⟨rr, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨cf, hcf, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases rr with
          | Err e =>
            have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
            subst hcf'
            simp only [residual_err, bind_ok] at hy
            have hy' := Result.ok_injective hy
            simp only [done.injEq] at hy'
            subst hy'
            intro x hx
            cases hx
          | Ok v =>
            have hcf' := Result.ok_injective ((branch_ok v).symm.trans hcf)
            subst hcf'
            try dsimp only at hy
            obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            simp at hy
        · intro x' hx
          refine ⟨trivial, ?_⟩
          obtain ⟨rr, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨cf, hcf, hx⟩ := (bind_eq_ok _ _ _).mp hx
          cases rr with
          | Err e =>
            have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
            subst hcf'
            simp [residual_err, bind_ok] at hx
          | Ok v =>
            have hcf' := Result.ok_injective ((branch_ok v).symm.trans hcf)
            subst hcf'
            try dsimp only at hx
            obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
            obtain ⟨fi1, hfi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
            have hx' := Result.ok_injective hx
            simp only [cont.injEq] at hx'
            subst hx'
            have h1 := add1_ok _ _ hfi1
            have hlt' : fi.val < n := hlt
            dsimp only
            omega
      · constructor
        · intro y hy x hx
          subst hx
          try dsimp only at hy
          obtain ⟨rr, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨cf, hcf, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases rr with
          | Err e =>
            exfalso
            have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
            subst hcf'
            simp [residual_err, bind_ok] at hy
          | Ok v =>
            have hcf' := Result.ok_injective ((branch_ok v).symm.trans hcf)
            subst hcf'
            try dsimp only at hy
            obtain ⟨chunks1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            obtain ⟨r1, hr1, hy⟩ := (bind_eq_ok _ _ _).mp hy
            cases r1 with
            | Err e => cases Result.ok_injective hy
            | Ok t =>
              obtain ⟨t1, t2, t3, t4, t5⟩ := t
              have hy' := Result.ok_injective hy
              simp only [done.injEq, core.result.Result.Ok.injEq] at hy'
              subst hy'
              exact finish_walk_sites_lits prog out w chunks1 _ hr1
        · intro x' hx
          try dsimp only at hx
          obtain ⟨rr, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨cf, hcf, hx⟩ := (bind_eq_ok _ _ _).mp hx
          cases rr with
          | Err e =>
            have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
            subst hcf'
            simp [residual_err, bind_ok] at hx
          | Ok v =>
            have hcf' := Result.ok_injective ((branch_ok v).symm.trans hcf)
            subst hcf'
            try dsimp only at hx
            obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
            obtain ⟨r1, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
            cases r1 with
            | Err e => cases Result.ok_injective hx
            | Ok t =>
              obtain ⟨t1, t2, t3, t4, t5⟩ := t
              cases Result.ok_injective hx) _ _ trivial h (reds, steps, rets) rfl


/-- **The certified layout check ran the literal check** (`encode/verify.rs`, `finish_walk_sites`'s
`lits::check(prog, out)?`). -/
theorem verify_certified_lits (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (out : encode.CompiledProgram) (w : encode.EncodeWitness) (x)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok x)) :
    encode.verify.lits.check prog out = ok (.Ok ()) := by
  obtain ⟨-, hl⟩ := BeamcProofs.EncodeVerify.Certified.verify_certified_narrowKinds prog out w x h
  obtain ⟨reds, steps, rets⟩ := x
  exact verify_encoded_layout_lits prog out w reds steps rets hl

end BeamcProofs.EncodeVerify.Rows
